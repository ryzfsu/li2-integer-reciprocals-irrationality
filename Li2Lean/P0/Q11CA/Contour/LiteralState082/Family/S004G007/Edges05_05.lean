/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G007.Coordinates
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
def q11EdgeS004G007082P05U : Rat := ((143913229833295884733 : Rat) / 108999970900023522500)
def q11EdgeS004G007082P05LogArgument : Rat := ((25430692460732380097282697226953222481289 : Rat) / 11880993656205974713630991053308006250000)
def q11EdgeS004G007082P05AtanArgument : Rat := ((143913229833295884733 : Rat) / 68699888935000000000)
theorem q11EdgeS004G007082P05U_exact : q11EdgeS004G007082X - pinnedEdge 5 = q11EdgeS004G007082P05U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (28 : Int) * 217999941800047045000) * (108999970900023522500 : Int) = (143913229833295884733 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 5) = N3.frac (143913229833295884733) (108999970900023522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P05U = N3.frac (143913229833295884733) (108999970900023522500) := rfl
  have hInt9 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143913229833295884733 : Int) * 108999970900023522500 = (143913229833295884733 : Int) * 108999970900023522500 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 5) = q11EdgeS004G007082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P05LogArgument_exact : q11EdgeS004G007082P05U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P05LogArgument := by
  have hBridge1 : q11EdgeS004G007082P05U = N3.frac (143913229833295884733) (108999970900023522500) := rfl
  have hInt2 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143913229833295884733 : Int) * (143913229833295884733 : Int) * (11880993656205974713630991053308006250000 : Int) = (20711017721051044663057697226953222481289 : Int) * 108999970900023522500 * 108999970900023522500 := rfl
  have hBridge6 : (q11EdgeS004G007082P05U * q11EdgeS004G007082P05U) = N3.frac (20711017721051044663057697226953222481289) (11880993656205974713630991053308006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05U ^ 2) = (q11EdgeS004G007082P05U * q11EdgeS004G007082P05U) := pow_two q11EdgeS004G007082P05U
  have hBridge8 : (q11EdgeS004G007082P05U ^ 2) = N3.frac (20711017721051044663057697226953222481289) (11880993656205974713630991053308006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt10 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27479955574000000 : Int) * (27479955574000000 : Int) * (1900958984992955954180958568529281 : Int) = (755147958349013669476000000000000 : Int) * 43599988360009409 * 43599988360009409 := rfl
  have hBridge14 : (q11EdgeS004G007082Y * q11EdgeS004G007082Y) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G007082Y ^ 2) = (q11EdgeS004G007082Y * q11EdgeS004G007082Y) := pow_two q11EdgeS004G007082Y
  have hBridge16 : (q11EdgeS004G007082Y ^ 2) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := hBridge15.trans hBridge14
  have hInt17 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((20711017721051044663057697226953222481289 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 11880993656205974713630991053308006250000) * (11880993656205974713630991053308006250000 : Int) = (25430692460732380097282697226953222481289 : Int) * 11880993656205974713630991053308006250000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P05U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (25430692460732380097282697226953222481289) (11880993656205974713630991053308006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P05LogArgument = N3.frac (25430692460732380097282697226953222481289) (11880993656205974713630991053308006250000) := rfl
  have hInt23 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25430692460732380097282697226953222481289 : Int) * 11880993656205974713630991053308006250000 = (25430692460732380097282697226953222481289 : Int) * 11880993656205974713630991053308006250000 := rfl
  have hBridge26 : ((q11EdgeS004G007082P05U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P05AtanArgument_exact : q11EdgeS004G007082P05U / q11EdgeS004G007082Y = q11EdgeS004G007082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P05U = N3.frac (143913229833295884733) (108999970900023522500) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143913229833295884733 : Int) * 43599988360009409 * (68699888935000000000 : Int) = (143913229833295884733 : Int) * 108999970900023522500 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P05U / q11EdgeS004G007082Y) = N3.frac (143913229833295884733) (68699888935000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P05AtanArgument = N3.frac (143913229833295884733) (68699888935000000000) := rfl
  have hInt10 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (143913229833295884733 : Int) * 68699888935000000000 = (143913229833295884733 : Int) * 68699888935000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P05U / q11EdgeS004G007082Y) = q11EdgeS004G007082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P05LogK : Int := 1
def q11EdgeS004G007082P05LogDown : Rat := ((588362869135 : Rat) / 549755813888)
def q11EdgeS004G007082P05LogUp : Rat := ((1176725738271 : Rat) / 1099511627776)
def q11EdgeS004G007082P05LogY : Rat := ((38607055247 : Rat) / 1138118683023)
theorem q11EdgeS004G007082P05LogK_exact : logRed q11EdgeS004G007082P05LogArgument = q11EdgeS004G007082P05LogK := by
  have hBridge1 : q11EdgeS004G007082P05LogArgument = N3.frac (25430692460732380097282697226953222481289) (11880993656205974713630991053308006250000) := rfl
  have hInt2 : (11880993656205974713630991053308006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1359953853384302791773781988312401694391 : Int) * 25430692460732380097282697226953222481289 + (2910915467759640612056583689734530091663 : Int) * 11880993656205974713630991053308006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P05LogArgument.num = (25430692460732380097282697226953222481289 : Int) ∧ q11EdgeS004G007082P05LogArgument.den = (11880993656205974713630991053308006250000 : Nat) := N3.canonical hInt2 (-1359953853384302791773781988312401694391) (2910915467759640612056583689734530091663) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 25430692460732380097282697226953222481289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25430692460732380097282697226953222481289 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25430692460732380097282697226953222481289 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11880993656205974713630991053308006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11880993656205974713630991053308006250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11880993656205974713630991053308006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23761987312411949427261982106616012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25430692460732380097282697226953222481289 : Int) * 1 * (23761987312411949427261982106616012500000 : Int) = (25430692460732380097282697226953222481289 : Int) * 11880993656205974713630991053308006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P05LogArgument / pow2z (1 : Int)) = N3.frac (25430692460732380097282697226953222481289) (23761987312411949427261982106616012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (23761987312411949427261982106616012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23761987312411949427261982106616012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25430692460732380097282697226953222481289 : Int) * 3 ≤ (4 : Int) * 23761987312411949427261982106616012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18755871867450657417199836745604382556133 rfl
  have hBridge42 : (q11EdgeS004G007082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (23761987312411949427261982106616012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23761987312411949427261982106616012499999 rfl
  have hInt45 : (2 : Int) * 23761987312411949427261982106616012500000 ≤ (25430692460732380097282697226953222481289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28768102757373241437324127467627642443867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G007082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25430692460732380097282697226953222481289 : Int) - (Nat.log2 11880993656205974713630991053308006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G007082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G007082P05LogDown_exact : rdn (q11EdgeS004G007082P05LogArgument / pow2z q11EdgeS004G007082P05LogK) = q11EdgeS004G007082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogArgument = N3.frac (25430692460732380097282697226953222481289) (11880993656205974713630991053308006250000) := rfl
  have hInt10 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23761987312411949427261982106616012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25430692460732380097282697226953222481289 : Int) * 1 * (23761987312411949427261982106616012500000 : Int) = (25430692460732380097282697226953222481289 : Int) * 11880993656205974713630991053308006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P05LogArgument / pow2z q11EdgeS004G007082P05LogK) = N3.frac (25430692460732380097282697226953222481289) (23761987312411949427261982106616012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (23761987312411949427261982106616012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1176725738270 : Int) * 23761987312411949427261982106616012500000 ≤ (25430692460732380097282697226953222481289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10385877709284103335841790944697717683264 rfl
  have hInt18 : (25430692460732380097282697226953222481289 : Int) * 1099511627776 < ((1176725738270 : Int)+1) * 23761987312411949427261982106616012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13376109603127846091420191161918294816735 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P05LogArgument / pow2z q11EdgeS004G007082P05LogK)) = N3.frac (1176725738270) 1099511627776 := root129_rdn_cert (1176725738270 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P05LogDown = N3.frac (588362869135) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1176725738270 : Int) * 549755813888 = (588362869135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P05LogArgument / pow2z q11EdgeS004G007082P05LogK)) = q11EdgeS004G007082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P05LogUp_exact : rup (q11EdgeS004G007082P05LogArgument / pow2z q11EdgeS004G007082P05LogK) = q11EdgeS004G007082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogArgument = N3.frac (25430692460732380097282697226953222481289) (11880993656205974713630991053308006250000) := rfl
  have hInt10 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23761987312411949427261982106616012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25430692460732380097282697226953222481289 : Int) * 1 * (23761987312411949427261982106616012500000 : Int) = (25430692460732380097282697226953222481289 : Int) * 11880993656205974713630991053308006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P05LogArgument / pow2z q11EdgeS004G007082P05LogK) = N3.frac (25430692460732380097282697226953222481289) (23761987312411949427261982106616012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (23761987312411949427261982106616012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1176725738271 : Int)-1) * 23761987312411949427261982106616012500000 < (25430692460732380097282697226953222481289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10385877709284103335841790944697717683263 rfl
  have hInt18 : (25430692460732380097282697226953222481289 : Int) * 1099511627776 ≤ (1176725738271 : Int) * 23761987312411949427261982106616012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13376109603127846091420191161918294816736 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P05LogArgument / pow2z q11EdgeS004G007082P05LogK)) = N3.frac (1176725738271) 1099511627776 := root129_rup_cert (1176725738271 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P05LogUp = N3.frac (1176725738271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1176725738271 : Int) * 1099511627776 = (1176725738271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P05LogArgument / pow2z q11EdgeS004G007082P05LogK)) = q11EdgeS004G007082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P05LogY_exact : logCoordinate q11EdgeS004G007082P05LogDown = q11EdgeS004G007082P05LogY := by
  have hBridge1 : q11EdgeS004G007082P05LogDown = N3.frac (588362869135) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((588362869135 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (38607055247 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P05LogDown - (1 : Rat)) = N3.frac (38607055247) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((588362869135 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1138118683023 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P05LogDown + (1 : Rat)) = N3.frac (1138118683023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38607055247 : Int) * 549755813888 * (1138118683023 : Int) = (38607055247 : Int) * 549755813888 * (1138118683023 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P05LogDown - (1 : Rat)) / (q11EdgeS004G007082P05LogDown + (1 : Rat))) = N3.frac (38607055247) (1138118683023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P05LogDown = ((q11EdgeS004G007082P05LogDown - (1 : Rat)) / (q11EdgeS004G007082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P05LogDown = N3.frac (38607055247) (1138118683023) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt23 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38607055247 : Int) * 1138118683023 = (38607055247 : Int) * 1138118683023 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P05LogDown = q11EdgeS004G007082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P05LogH0 : Rat := ((200634160239021705705420078564639332207277359684920501275930125944662588461049813235657147814870941637305301042098701690644 : Rat) / 200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695)
def q11EdgeS004G007082P05LogH1 : Rat := ((51646612562806768483074124764007114207069144965532827673153878424445127180850860498771935020477661 : Rat) / 154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455)
def q11EdgeS004G007082P05LogH2 : Rat := ((23926277191314320182604016974474190598091031615127360546873359953428194464 : Rat) / 119533051188992801658874044581857590532406271277471930128945700417335743895)
def q11EdgeS004G007082P05LogH3 : Rat := ((2638965622836856798982061707580156159477150891793 : Rat) / 18456225838544922466797937040189853076233655762251)
def q11EdgeS004G007082P05LogH4 : Rat := ((1584652227282187958298100 : Rat) / 14248455503106087432603819)
def q11EdgeS004G007082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P05LogP1 : Rat := ((1490504714844910231009 : Rat) / 1295314136646007948418529)
def q11EdgeS004G007082P05LogP2 : Rat := ((2221604304974907161165360251315681745158081 : Rat) / 1677838712594992951527085185471804825112150523841)
def q11EdgeS004G007082P05LogP3 : Rat := ((3311311691084848981956264885582801266869705365179672484933133729 : Rat) / 2173328203436232757434073537851956191498295841408580547799012734860649889)
def q11EdgeS004G007082P05LogP4 : Rat := ((4935525687883040307441215952958382162807027442579613914166653581902713596887679602561 : Rat) / 2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281)
def q11EdgeS004G007082P05LogP5 : Rat := ((7356424308027840407993254874109887011979312625632469463763932620523557681162881223049151648979791818014049 : Rat) / 3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649)
def q11EdgeS004G007082P05LogP6 : Rat := ((10964785115515202332849655282385228931160539787527242748053353863428658536873053319694712328427740170589559336857964228197445441 : Rat) / 4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321)
theorem q11EdgeS004G007082P05LogH6_exact : hsum (q11EdgeS004G007082P05LogY ^ 2) 6 0 = q11EdgeS004G007082P05LogH6 := by
  have hBridge1 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt2 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge6 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge8 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P05LogH5_exact : hsum (q11EdgeS004G007082P05LogY ^ 2) 5 1 = q11EdgeS004G007082P05LogH5 := by
  have hBridge1 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt2 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge6 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge8 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1490504714844910231009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1295314136646007948418529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH6)) = q11EdgeS004G007082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 5 0 q11EdgeS004G007082P05LogH6 q11EdgeS004G007082P05LogH5 q11EdgeS004G007082P05LogH6_exact hBridge32
theorem q11EdgeS004G007082P05LogH4_exact : hsum (q11EdgeS004G007082P05LogY ^ 2) 4 2 = q11EdgeS004G007082P05LogH4 := by
  have hBridge1 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt2 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge6 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge8 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogH4 = N3.frac (1584652227282187958298100) (14248455503106087432603819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14248455503106087432603819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1490504714844910231009 : Int) * (1 : Int) * (14248455503106087432603819 : Int) = (1490504714844910231009 : Int) * 1295314136646007948418529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH5) = N3.frac (1490504714844910231009) (14248455503106087432603819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14248455503106087432603819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14248455503106087432603819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14248455503106087432603819 + (1490504714844910231009 : Int) * 9) * (14248455503106087432603819 : Int) = (1584652227282187958298100 : Int) * 9 * 14248455503106087432603819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH5)) = N3.frac (1584652227282187958298100) (14248455503106087432603819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14248455503106087432603819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14248455503106087432603819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1584652227282187958298100 : Int) * 14248455503106087432603819 = (1584652227282187958298100 : Int) * 14248455503106087432603819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH5)) = q11EdgeS004G007082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 4 1 q11EdgeS004G007082P05LogH5 q11EdgeS004G007082P05LogH4 q11EdgeS004G007082P05LogH5_exact hBridge32
theorem q11EdgeS004G007082P05LogH3_exact : hsum (q11EdgeS004G007082P05LogY ^ 2) 3 3 = q11EdgeS004G007082P05LogH3 := by
  have hBridge1 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt2 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge6 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge8 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogH3 = N3.frac (2638965622836856798982061707580156159477150891793) (18456225838544922466797937040189853076233655762251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P05LogH4 = N3.frac (1584652227282187958298100) (14248455503106087432603819) := rfl
  have hInt19 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14248455503106087432603819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18456225838544922466797937040189853076233655762251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1490504714844910231009 : Int) * (1584652227282187958298100 : Int) * (18456225838544922466797937040189853076233655762251 : Int) = (2361931616153589439499273267320005729485782900 : Int) * 1295314136646007948418529 * 14248455503106087432603819 := rfl
  have hBridge23 : ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH4) = N3.frac (2361931616153589439499273267320005729485782900) (18456225838544922466797937040189853076233655762251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18456225838544922466797937040189853076233655762251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18456225838544922466797937040189853076233655762251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18456225838544922466797937040189853076233655762251 + (2361931616153589439499273267320005729485782900 : Int) * 7) * (18456225838544922466797937040189853076233655762251 : Int) = (2638965622836856798982061707580156159477150891793 : Int) * 7 * 18456225838544922466797937040189853076233655762251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH4)) = N3.frac (2638965622836856798982061707580156159477150891793) (18456225838544922466797937040189853076233655762251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18456225838544922466797937040189853076233655762251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18456225838544922466797937040189853076233655762251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2638965622836856798982061707580156159477150891793 : Int) * 18456225838544922466797937040189853076233655762251 = (2638965622836856798982061707580156159477150891793 : Int) * 18456225838544922466797937040189853076233655762251 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH4)) = q11EdgeS004G007082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 3 2 q11EdgeS004G007082P05LogH4 q11EdgeS004G007082P05LogH3 q11EdgeS004G007082P05LogH4_exact hBridge32
theorem q11EdgeS004G007082P05LogH2_exact : hsum (q11EdgeS004G007082P05LogY ^ 2) 2 4 = q11EdgeS004G007082P05LogH2 := by
  have hBridge1 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt2 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge6 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge8 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogH2 = N3.frac (23926277191314320182604016974474190598091031615127360546873359953428194464) (119533051188992801658874044581857590532406271277471930128945700417335743895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P05LogH3 = N3.frac (2638965622836856798982061707580156159477150891793) (18456225838544922466797937040189853076233655762251) := rfl
  have hInt19 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18456225838544922466797937040189853076233655762251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23906610237798560331774808916371518106481254255494386025789140083467148779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1490504714844910231009 : Int) * (2638965622836856798982061707580156159477150891793 : Int) * (23906610237798560331774808916371518106481254255494386025789140083467148779 : Int) = (3933390703151970165841611620534498321955471926594904216843973992209137 : Int) * 1295314136646007948418529 * 18456225838544922466797937040189853076233655762251 := rfl
  have hBridge23 : ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH3) = N3.frac (3933390703151970165841611620534498321955471926594904216843973992209137) (23906610237798560331774808916371518106481254255494386025789140083467148779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23906610237798560331774808916371518106481254255494386025789140083467148779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119533051188992801658874044581857590532406271277471930128945700417335743895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23906610237798560331774808916371518106481254255494386025789140083467148779 + (3933390703151970165841611620534498321955471926594904216843973992209137 : Int) * 5) * (119533051188992801658874044581857590532406271277471930128945700417335743895 : Int) = (23926277191314320182604016974474190598091031615127360546873359953428194464 : Int) * 5 * 23906610237798560331774808916371518106481254255494386025789140083467148779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH3)) = N3.frac (23926277191314320182604016974474190598091031615127360546873359953428194464) (119533051188992801658874044581857590532406271277471930128945700417335743895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119533051188992801658874044581857590532406271277471930128945700417335743895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119533051188992801658874044581857590532406271277471930128945700417335743895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23926277191314320182604016974474190598091031615127360546873359953428194464 : Int) * 119533051188992801658874044581857590532406271277471930128945700417335743895 = (23926277191314320182604016974474190598091031615127360546873359953428194464 : Int) * 119533051188992801658874044581857590532406271277471930128945700417335743895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH3)) = q11EdgeS004G007082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 2 3 q11EdgeS004G007082P05LogH3 q11EdgeS004G007082P05LogH2 q11EdgeS004G007082P05LogH3_exact hBridge32
theorem q11EdgeS004G007082P05LogH1_exact : hsum (q11EdgeS004G007082P05LogY ^ 2) 1 5 = q11EdgeS004G007082P05LogH1 := by
  have hBridge1 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt2 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge6 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge8 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogH1 = N3.frac (51646612562806768483074124764007114207069144965532827673153878424445127180850860498771935020477661) (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P05LogH2 = N3.frac (23926277191314320182604016974474190598091031615127360546873359953428194464) (119533051188992801658874044581857590532406271277471930128945700417335743895) := rfl
  have hInt19 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119533051188992801658874044581857590532406271277471930128945700417335743895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1490504714844910231009 : Int) * (23926277191314320182604016974474190598091031615127360546873359953428194464 : Int) * (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 : Int) = (35662228962340230476775378049603549802863507658011754001840741550218747440019728562072014934176 : Int) * 1295314136646007948418529 * 119533051188992801658874044581857590532406271277471930128945700417335743895 := rfl
  have hBridge23 : ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH2) = N3.frac (35662228962340230476775378049603549802863507658011754001840741550218747440019728562072014934176) (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 + (35662228962340230476775378049603549802863507658011754001840741550218747440019728562072014934176 : Int) * 3) * (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 : Int) = (51646612562806768483074124764007114207069144965532827673153878424445127180850860498771935020477661 : Int) * 3 * 154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH2)) = N3.frac (51646612562806768483074124764007114207069144965532827673153878424445127180850860498771935020477661) (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51646612562806768483074124764007114207069144965532827673153878424445127180850860498771935020477661 : Int) * 154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 = (51646612562806768483074124764007114207069144965532827673153878424445127180850860498771935020477661 : Int) * 154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH2)) = q11EdgeS004G007082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 1 4 q11EdgeS004G007082P05LogH2 q11EdgeS004G007082P05LogH1 q11EdgeS004G007082P05LogH2_exact hBridge32
theorem q11EdgeS004G007082P05LogH0_exact : hsum (q11EdgeS004G007082P05LogY ^ 2) 0 6 = q11EdgeS004G007082P05LogH0 := by
  have hBridge1 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt2 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge6 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge8 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P05LogH0 = N3.frac (200634160239021705705420078564639332207277359684920501275930125944662588461049813235657147814870941637305301042098701690644) (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P05LogH1 = N3.frac (51646612562806768483074124764007114207069144965532827673153878424445127180850860498771935020477661) (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455) := rfl
  have hInt19 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1490504714844910231009 : Int) * (51646612562806768483074124764007114207069144965532827673153878424445127180850860498771935020477661 : Int) * (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 : Int) = (76979519530631860846402000452639680516000671168290284302249957811115786264589971463393045824117468831151671701033989949 : Int) * 1295314136646007948418529 * 154832851001533284757792048157872531971798844373624447757456113048684725300232522310629589016630455 := rfl
  have hBridge23 : ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH1) = N3.frac (76979519530631860846402000452639680516000671168290284302249957811115786264589971463393045824117468831151671701033989949) (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 + (76979519530631860846402000452639680516000671168290284302249957811115786264589971463393045824117468831151671701033989949 : Int) * 1) * (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 : Int) = (200634160239021705705420078564639332207277359684920501275930125944662588461049813235657147814870941637305301042098701690644 : Int) * 1 * 200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH1)) = N3.frac (200634160239021705705420078564639332207277359684920501275930125944662588461049813235657147814870941637305301042098701690644) (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200634160239021705705420078564639332207277359684920501275930125944662588461049813235657147814870941637305301042098701690644 : Int) * 200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 = (200634160239021705705420078564639332207277359684920501275930125944662588461049813235657147814870941637305301042098701690644 : Int) * 200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P05LogY ^ 2) * q11EdgeS004G007082P05LogH1)) = q11EdgeS004G007082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 0 5 q11EdgeS004G007082P05LogH1 q11EdgeS004G007082P05LogH0 q11EdgeS004G007082P05LogH1_exact hBridge32
theorem q11EdgeS004G007082P05LogP0_exact : (q11EdgeS004G007082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P05LogP0 := by
  have hBridge1 : q11EdgeS004G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P05LogP1_exact : (q11EdgeS004G007082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P05LogP1 := by
  have hBridge1 : q11EdgeS004G007082P05LogP1 = N3.frac (1490504714844910231009) (1295314136646007948418529) := rfl
  have hBridge2 : q11EdgeS004G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt4 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge8 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge10 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1490504714844910231009 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1 * 1295314136646007948418529 := rfl
  have hBridge15 : (q11EdgeS004G007082P05LogP0 * (q11EdgeS004G007082P05LogY ^ 2)) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1490504714844910231009 : Int) * 1295314136646007948418529 = (1490504714844910231009 : Int) * 1295314136646007948418529 := rfl
  have hBridge19 : (q11EdgeS004G007082P05LogP0 * (q11EdgeS004G007082P05LogY ^ 2)) = q11EdgeS004G007082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 0 q11EdgeS004G007082P05LogP0 q11EdgeS004G007082P05LogP1 q11EdgeS004G007082P05LogP0_exact hBridge19
theorem q11EdgeS004G007082P05LogP2_exact : (q11EdgeS004G007082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P05LogP2 := by
  have hBridge1 : q11EdgeS004G007082P05LogP2 = N3.frac (2221604304974907161165360251315681745158081) (1677838712594992951527085185471804825112150523841) := rfl
  have hBridge2 : q11EdgeS004G007082P05LogP1 = N3.frac (1490504714844910231009) (1295314136646007948418529) := rfl
  have hBridge3 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt4 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge8 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge10 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge9.trans hBridge8
  have hInt11 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1677838712594992951527085185471804825112150523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1490504714844910231009 : Int) * (1490504714844910231009 : Int) * (1677838712594992951527085185471804825112150523841 : Int) = (2221604304974907161165360251315681745158081 : Int) * 1295314136646007948418529 * 1295314136646007948418529 := rfl
  have hBridge15 : (q11EdgeS004G007082P05LogP1 * (q11EdgeS004G007082P05LogY ^ 2)) = N3.frac (2221604304974907161165360251315681745158081) (1677838712594992951527085185471804825112150523841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1677838712594992951527085185471804825112150523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1677838712594992951527085185471804825112150523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2221604304974907161165360251315681745158081 : Int) * 1677838712594992951527085185471804825112150523841 = (2221604304974907161165360251315681745158081 : Int) * 1677838712594992951527085185471804825112150523841 := rfl
  have hBridge19 : (q11EdgeS004G007082P05LogP1 * (q11EdgeS004G007082P05LogY ^ 2)) = q11EdgeS004G007082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 1 q11EdgeS004G007082P05LogP1 q11EdgeS004G007082P05LogP2 q11EdgeS004G007082P05LogP1_exact hBridge19
theorem q11EdgeS004G007082P05LogP3_exact : (q11EdgeS004G007082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P05LogP3 := by
  have hBridge1 : q11EdgeS004G007082P05LogP3 = N3.frac (3311311691084848981956264885582801266869705365179672484933133729) (2173328203436232757434073537851956191498295841408580547799012734860649889) := rfl
  have hBridge2 : q11EdgeS004G007082P05LogP2 = N3.frac (2221604304974907161165360251315681745158081) (1677838712594992951527085185471804825112150523841) := rfl
  have hBridge3 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt4 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge8 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge10 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge9.trans hBridge8
  have hInt11 : (1677838712594992951527085185471804825112150523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2173328203436232757434073537851956191498295841408580547799012734860649889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2221604304974907161165360251315681745158081 : Int) * (1490504714844910231009 : Int) * (2173328203436232757434073537851956191498295841408580547799012734860649889 : Int) = (3311311691084848981956264885582801266869705365179672484933133729 : Int) * 1677838712594992951527085185471804825112150523841 * 1295314136646007948418529 := rfl
  have hBridge15 : (q11EdgeS004G007082P05LogP2 * (q11EdgeS004G007082P05LogY ^ 2)) = N3.frac (3311311691084848981956264885582801266869705365179672484933133729) (2173328203436232757434073537851956191498295841408580547799012734860649889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2173328203436232757434073537851956191498295841408580547799012734860649889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2173328203436232757434073537851956191498295841408580547799012734860649889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3311311691084848981956264885582801266869705365179672484933133729 : Int) * 2173328203436232757434073537851956191498295841408580547799012734860649889 = (3311311691084848981956264885582801266869705365179672484933133729 : Int) * 2173328203436232757434073537851956191498295841408580547799012734860649889 := rfl
  have hBridge19 : (q11EdgeS004G007082P05LogP2 * (q11EdgeS004G007082P05LogY ^ 2)) = q11EdgeS004G007082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 2 q11EdgeS004G007082P05LogP2 q11EdgeS004G007082P05LogP3 q11EdgeS004G007082P05LogP2_exact hBridge19
theorem q11EdgeS004G007082P05LogP4_exact : (q11EdgeS004G007082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P05LogP4 := by
  have hBridge1 : q11EdgeS004G007082P05LogP4 = N3.frac (4935525687883040307441215952958382162807027442579613914166653581902713596887679602561) (2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281) := rfl
  have hBridge2 : q11EdgeS004G007082P05LogP3 = N3.frac (3311311691084848981956264885582801266869705365179672484933133729) (2173328203436232757434073537851956191498295841408580547799012734860649889) := rfl
  have hBridge3 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt4 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge8 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge10 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge9.trans hBridge8
  have hInt11 : (2173328203436232757434073537851956191498295841408580547799012734860649889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3311311691084848981956264885582801266869705365179672484933133729 : Int) * (1490504714844910231009 : Int) * (2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281 : Int) = (4935525687883040307441215952958382162807027442579613914166653581902713596887679602561 : Int) * 2173328203436232757434073537851956191498295841408580547799012734860649889 * 1295314136646007948418529 := rfl
  have hBridge15 : (q11EdgeS004G007082P05LogP3 * (q11EdgeS004G007082P05LogY ^ 2)) = N3.frac (4935525687883040307441215952958382162807027442579613914166653581902713596887679602561) (2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4935525687883040307441215952958382162807027442579613914166653581902713596887679602561 : Int) * 2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281 = (4935525687883040307441215952958382162807027442579613914166653581902713596887679602561 : Int) * 2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281 := rfl
  have hBridge19 : (q11EdgeS004G007082P05LogP3 * (q11EdgeS004G007082P05LogY ^ 2)) = q11EdgeS004G007082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 3 q11EdgeS004G007082P05LogP3 q11EdgeS004G007082P05LogP4 q11EdgeS004G007082P05LogP3_exact hBridge19
theorem q11EdgeS004G007082P05LogP5_exact : (q11EdgeS004G007082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P05LogP5 := by
  have hBridge1 : q11EdgeS004G007082P05LogP5 = N3.frac (7356424308027840407993254874109887011979312625632469463763932620523557681162881223049151648979791818014049) (3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649) := rfl
  have hBridge2 : q11EdgeS004G007082P05LogP4 = N3.frac (4935525687883040307441215952958382162807027442579613914166653581902713596887679602561) (2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281) := rfl
  have hBridge3 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt4 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge8 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge10 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge9.trans hBridge8
  have hInt11 : (2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4935525687883040307441215952958382162807027442579613914166653581902713596887679602561 : Int) * (1490504714844910231009 : Int) * (3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649 : Int) = (7356424308027840407993254874109887011979312625632469463763932620523557681162881223049151648979791818014049 : Int) * 2815142745482423359232582693779500581305433534065899050135565691794267732731500405647810709393281 * 1295314136646007948418529 := rfl
  have hBridge15 : (q11EdgeS004G007082P05LogP4 * (q11EdgeS004G007082P05LogY ^ 2)) = N3.frac (7356424308027840407993254874109887011979312625632469463763932620523557681162881223049151648979791818014049) (3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7356424308027840407993254874109887011979312625632469463763932620523557681162881223049151648979791818014049 : Int) * 3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649 = (7356424308027840407993254874109887011979312625632469463763932620523557681162881223049151648979791818014049 : Int) * 3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649 := rfl
  have hBridge19 : (q11EdgeS004G007082P05LogP4 * (q11EdgeS004G007082P05LogY ^ 2)) = q11EdgeS004G007082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 4 q11EdgeS004G007082P05LogP4 q11EdgeS004G007082P05LogP5 q11EdgeS004G007082P05LogP4_exact hBridge19
theorem q11EdgeS004G007082P05LogP6_exact : (q11EdgeS004G007082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P05LogP6 := by
  have hBridge1 : q11EdgeS004G007082P05LogP6 = N3.frac (10964785115515202332849655282385228931160539787527242748053353863428658536873053319694712328427740170589559336857964228197445441) (4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321) := rfl
  have hBridge2 : q11EdgeS004G007082P05LogP5 = N3.frac (7356424308027840407993254874109887011979312625632469463763932620523557681162881223049151648979791818014049) (3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649) := rfl
  have hBridge3 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hInt4 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge8 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge10 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge9.trans hBridge8
  have hInt11 : (3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7356424308027840407993254874109887011979312625632469463763932620523557681162881223049151648979791818014049 : Int) * (1490504714844910231009 : Int) * (4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321 : Int) = (10964785115515202332849655282385228931160539787527242748053353863428658536873053319694712328427740170589559336857964228197445441 : Int) * 3646494194899837706264975937530667136850206527522767472575052290670026775905185877530795541255396803063166352189048503649 * 1295314136646007948418529 := rfl
  have hBridge15 : (q11EdgeS004G007082P05LogP5 * (q11EdgeS004G007082P05LogY ^ 2)) = N3.frac (10964785115515202332849655282385228931160539787527242748053353863428658536873053319694712328427740170589559336857964228197445441) (4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10964785115515202332849655282385228931160539787527242748053353863428658536873053319694712328427740170589559336857964228197445441 : Int) * 4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321 = (10964785115515202332849655282385228931160539787527242748053353863428658536873053319694712328427740170589559336857964228197445441 : Int) * 4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321 := rfl
  have hBridge19 : (q11EdgeS004G007082P05LogP5 * (q11EdgeS004G007082P05LogY ^ 2)) = q11EdgeS004G007082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05LogY ^ 2) 5 q11EdgeS004G007082P05LogP5 q11EdgeS004G007082P05LogP6 q11EdgeS004G007082P05LogP5_exact hBridge19
def q11EdgeS004G007082P05LogPositive : QI := ⟨((209186720967 : Rat) / 274877906944), ((418373441935 : Rat) / 549755813888)⟩
theorem q11EdgeS004G007082P05LogPositive_exact : logPos q11EdgeS004G007082P05LogArgument q11EdgeS004G007082P05LogK = q11EdgeS004G007082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P05LogArgument q11EdgeS004G007082P05LogK q11EdgeS004G007082P05LogDown q11EdgeS004G007082P05LogUp q11EdgeS004G007082P05LogY q11EdgeS004G007082P05LogH0 q11EdgeS004G007082P05LogP6 q11EdgeS004G007082P05LogPositive
    q11EdgeS004G007082P05LogDown_exact q11EdgeS004G007082P05LogUp_exact q11EdgeS004G007082P05LogY_exact q11EdgeS004G007082P05LogH0_exact q11EdgeS004G007082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P05LogDown = N3.frac (588362869135) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G007082P05LogUp = N3.frac (1176725738271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P05LogY = N3.frac (38607055247) (1138118683023) := rfl
  have hBridge7 : q11EdgeS004G007082P05LogH0 = N3.frac (200634160239021705705420078564639332207277359684920501275930125944662588461049813235657147814870941637305301042098701690644) (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695) := rfl
  have hBridge8 : q11EdgeS004G007082P05LogP6 = N3.frac (10964785115515202332849655282385228931160539787527242748053353863428658536873053319694712328427740170589559336857964228197445441) (4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (588362869135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588362869134 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1138118683023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1138118683022 rfl
  have hInt15 : (0 : Int) * 1138118683023 ≤ (38607055247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38607055247 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G007082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38607055247 : Int) * (200634160239021705705420078564639332207277359684920501275930125944662588461049813235657147814870941637305301042098701690644 : Int) * (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 : Int) = (7745894108783361717401328080488111159155543480808016305562768363657256617489774847208047336039167771966358393538271248997665211009068 : Int) * 1138118683023 * 200557180719491073844573676564186692526761359013752210991627875986851472674785223264193754769046824168474149370397667700695 := rfl
  have hBridge21 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0) = N3.frac (7745894108783361717401328080488111159155543480808016305562768363657256617489774847208047336039167771966358393538271248997665211009068) (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7745894108783361717401328080488111159155543480808016305562768363657256617489774847208047336039167771966358393538271248997665211009068 : Int) * (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 : Int) = (15491788217566723434802656160976222318311086961616032611125536727314513234979549694416094672078335543932716787076542497995330422018136 : Int) * 1 * 228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) = N3.frac (15491788217566723434802656160976222318311086961616032611125536727314513234979549694416094672078335543932716787076542497995330422018136) (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5375739118177903604557914484341106952061902534163412069622247316830234500362857555120656856473713323557042178423887652509767021471436881066696721462414626383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38607055247 : Int) * (10964785115515202332849655282385228931160539787527242748053353863428658536873053319694712328427740170589559336857964228197445441 : Int) * (5375739118177903604557914484341106952061902534163412069622247316830234500362857555120656856473713323557042178423887652509767021471436881066696721462414626383 : Int) = (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927 : Int) * 1138118683023 * 4723355479851363118798158884637824100911655607926123457407426179040998748146299065642604847708956739847962036668705249315713764394091283435712321 := rfl
  have hBridge31 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) = N3.frac (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927) (5375739118177903604557914484341106952061902534163412069622247316830234500362857555120656856473713323557042178423887652509767021471436881066696721462414626383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1138118683023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (38607055247 : Int) * (38607055247 : Int) * (1295314136646007948418529 : Int) = (1490504714844910231009 : Int) * 1138118683023 * 1138118683023 := rfl
  have hBridge36 : (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) = N3.frac (1490504714844910231009) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G007082P05LogY ^ 2) = (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogY) := pow_two q11EdgeS004G007082P05LogY
  have hBridge38 : (q11EdgeS004G007082P05LogY ^ 2) = N3.frac (1490504714844910231009) (1295314136646007948418529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1295314136646007948418529 - (1490504714844910231009 : Int) * 1) * (1295314136646007948418529 : Int) = (1293823631931163038187520 : Int) * 1 * 1295314136646007948418529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2)) = N3.frac (1293823631931163038187520) (1295314136646007948418529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5375739118177903604557914484341106952061902534163412069622247316830234500362857555120656856473713323557042178423887652509767021471436881066696721462414626383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1295314136646007948418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5369553310214618701225598581823655976888978945758896303571070564799801033204102695966199846687259062343067107465062483554809926161948550775015761157071831040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1293823631931163038187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927 : Int) * 1295314136646007948418529 * (5369553310214618701225598581823655976888978945758896303571070564799801033204102695966199846687259062343067107465062483554809926161948550775015761157071831040 : Int) = (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927 : Int) * 5375739118177903604557914484341106952061902534163412069622247316830234500362857555120656856473713323557042178423887652509767021471436881066696721462414626383 * (1293823631931163038187520 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))) = N3.frac (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927) (5369553310214618701225598581823655976888978945758896303571070564799801033204102695966199846687259062343067107465062483554809926161948550775015761157071831040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5369553310214618701225598581823655976888978945758896303571070564799801033204102695966199846687259062343067107465062483554809926161948550775015761157071831040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927 : Int) * (2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520 : Int) = (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927 : Int) * 1 * 5369553310214618701225598581823655976888978945758896303571070564799801033204102695966199846687259062343067107465062483554809926161948550775015761157071831040 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2)))) = N3.frac (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927) (2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G007082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G007082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G007082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1176725738271 : Int) * 549755813888 - (588362869135 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G007082P05LogUp - q11EdgeS004G007082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1176725738270 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (588362869135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1176725738270 : Int) = (1 : Int) * 1099511627776 * (588362869135 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G007082P05LogUp - q11EdgeS004G007082P05LogDown) / q11EdgeS004G007082P05LogDown) = N3.frac (1) (1176725738270) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1968836213745360190449386146668673858192625613444928644642725873759927045508170988520939943785328322859124606070522910636763639592714468617505779090926338048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15491788217566723434802656160976222318311086961616032611125536727314513234979549694416094672078335543932716787076542497995330422018136 : Int) * 2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520 - (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927 : Int) * 228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985) * (1968836213745360190449386146668673858192625613444928644642725873759927045508170988520939943785328322859124606070522910636763639592714468617505779090926338048 : Int) = (133624277978403844241674883537159122785070846238055451954031820891388246361463098632411549928258644961593427340119543509758858158677927891197306129659521205 : Int) * 228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 * 2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) = N3.frac (133624277978403844241674883537159122785070846238055451954031820891388246361463098632411549928258644961593427340119543509758858158677927891197306129659521205) (1968836213745360190449386146668673858192625613444928644642725873759927045508170988520939943785328322859124606070522910636763639592714468617505779090926338048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G007082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1968836213745360190449386146668673858192625613444928644642725873759927045508170988520939943785328322859124606070522910636763639592714468617505779090926338048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (938814265129737944817250321707093171211540991518463442155230461959804079774938101063222858326591645650446227107297377889997310444218859013321771188224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((133624277978403844241674883537159122785070846238055451954031820891388246361463098632411549928258644961593427340119543509758858158677927891197306129659521205 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1968836213745360190449386146668673858192625613444928644642725873759927045508170988520939943785328322859124606070522910636763639592714468617505779090926338048) * (938814265129737944817250321707093171211540991518463442155230461959804079774938101063222858326591645650446227107297377889997310444218859013321771188224000000000000000000000 : Int) = (714453481922301340691075460491615474751049573087647798918447195537126185303686865308729594746359810510671348225974837203474410528371032250336413635826151707912589061471033 : Int) * 1968836213745360190449386146668673858192625613444928644642725873759927045508170988520939943785328322859124606070522910636763639592714468617505779090926338048 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) + ((q11EdgeS004G007082P05LogK : Rat) * L2.lo)) = N3.frac (714453481922301340691075460491615474751049573087647798918447195537126185303686865308729594746359810510671348225974837203474410528371032250336413635826151707912589061471033) (938814265129737944817250321707093171211540991518463442155230461959804079774938101063222858326591645650446227107297377889997310444218859013321771188224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29532543206180402856740792200030107872889384201673929669640888106398905682622564827814099156779924842886869091057843659551454593890717029262586686363895070720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15491788217566723434802656160976222318311086961616032611125536727314513234979549694416094672078335543932716787076542497995330422018136 : Int) * 2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520 + (423318064726178693332709924431951919282057719403405902291675934309031112976156156139030512037381773413312321879460108349968491364955278927 : Int) * 228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985) * (29532543206180402856740792200030107872889384201673929669640888106398905682622564827814099156779924842886869091057843659551454593890717029262586686363895070720 : Int) = (2004364169676057672938120677033318095095681031073774003515747140245753545838817034284857734399315109482572674924192167739253953728291302067266401973908954469 : Int) * 228257874391272988550790234166125318025659874104137356519445943097050164544934629480825217369648997047644445956857178185305777941800985 * 2684776655107309350612799290911827988444489472879448151785535282399900516602051347983099923343629531171533553732531241777404963080974275387507880578535915520 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) = N3.frac (2004364169676057672938120677033318095095681031073774003515747140245753545838817034284857734399315109482572674924192167739253953728291302067266401973908954469) (29532543206180402856740792200030107872889384201673929669640888106398905682622564827814099156779924842886869091057843659551454593890717029262586686363895070720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (29532543206180402856740792200030107872889384201673929669640888106398905682622564827814099156779924842886869091057843659551454593890717029262586686363895070720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1176725738270 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5906508641236080571348158440006021574577876840334785933928177621279781136524512965562819831355984968577373818211568731910290918778143405852517337272779014144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2004364169676057672938120677033318095095681031073774003515747140245753545838817034284857734399315109482572674924192167739253953728291302067266401973908954469 : Int) * 1176725738270 + (1 : Int) * 29532543206180402856740792200030107872889384201673929669640888106398905682622564827814099156779924842886869091057843659551454593890717029262586686363895070720) * (5906508641236080571348158440006021574577876840334785933928177621279781136524512965562819831355984968577373818211568731910290918778143405852517337272779014144 : Int) = (400872833940230978328116901582068810651518619383178779957404773941210422261608948800226141214982493347111570941670860807860984702771773086835032314989594081 : Int) * 29532543206180402856740792200030107872889384201673929669640888106398905682622564827814099156779924842886869091057843659551454593890717029262586686363895070720 * 1176725738270 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) + ((q11EdgeS004G007082P05LogUp - q11EdgeS004G007082P05LogDown) / q11EdgeS004G007082P05LogDown)) = N3.frac (400872833940230978328116901582068810651518619383178779957404773941210422261608948800226141214982493347111570941670860807860984702771773086835032314989594081) (5906508641236080571348158440006021574577876840334785933928177621279781136524512965562819831355984968577373818211568731910290918778143405852517337272779014144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G007082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5906508641236080571348158440006021574577876840334785933928177621279781136524512965562819831355984968577373818211568731910290918778143405852517337272779014144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2816442795389213834451750965121279513634622974555390326465691385879412239324814303189668574979774936951338681321892133669991931332656577039965313564672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((400872833940230978328116901582068810651518619383178779957404773941210422261608948800226141214982493347111570941670860807860984702771773086835032314989594081 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5906508641236080571348158440006021574577876840334785933928177621279781136524512965562819831355984968577373818211568731910290918778143405852517337272779014144) * (2816442795389213834451750965121279513634622974555390326465691385879412239324814303189668574979774936951338681321892133669991931332656577039965313564672000000000000000000000 : Int) = (2143360445769297480253176504123003316489693442348832471877167371345809092711038771339449850946085443222103322304280739126197855477396325694430320945925441261057578689384021 : Int) * 5906508641236080571348158440006021574577876840334785933928177621279781136524512965562819831355984968577373818211568731910290918778143405852517337272779014144 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) + ((q11EdgeS004G007082P05LogUp - q11EdgeS004G007082P05LogDown) / q11EdgeS004G007082P05LogDown)) + ((q11EdgeS004G007082P05LogK : Rat) * L2.hi)) = N3.frac (2143360445769297480253176504123003316489693442348832471877167371345809092711038771339449850946085443222103322304280739126197855477396325694430320945925441261057578689384021) (2816442795389213834451750965121279513634622974555390326465691385879412239324814303189668574979774936951338681321892133669991931332656577039965313564672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (938814265129737944817250321707093171211540991518463442155230461959804079774938101063222858326591645650446227107297377889997310444218859013321771188224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (836746883868 : Int) * 938814265129737944817250321707093171211540991518463442155230461959804079774938101063222858326591645650446227107297377889997310444218859013321771188224000000000000000000000 ≤ (714453481922301340691075460491615474751049573087647798918447195537126185303686865308729594746359810510671348225974837203474410528371032250336413635826151707912589061471033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485938593958776900654178599798413578648210896939249257071598620897415342555157140191296565842231390777610505346262441710164784457365338984318837746461298100587618902212608 rfl
  have hInt114 : (714453481922301340691075460491615474751049573087647798918447195537126185303686865308729594746359810510671348225974837203474410528371032250336413635826151707912589061471033 : Int) * 1099511627776 < ((836746883868 : Int)+1) * 938814265129737944817250321707093171211540991518463442155230461959804079774938101063222858326591645650446227107297377889997310444218859013321771188224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452875671170961044163071721908679592563330094579214185083631841062388737219780960871926292484360254872835721761034936179832525986853520029002933441762701899412381097787391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) + ((q11EdgeS004G007082P05LogK : Rat) * L2.lo))) = N3.frac (836746883868) 1099511627776 := root129_rdn_cert (836746883868 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2816442795389213834451750965121279513634622974555390326465691385879412239324814303189668574979774936951338681321892133669991931332656577039965313564672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((836746883870 : Int)-1) * 2816442795389213834451750965121279513634622974555390326465691385879412239324814303189668574979774936951338681321892133669991931332656577039965313564672000000000000000000000 < (2143360445769297480253176504123003316489693442348832471877167371345809092711038771339449850946085443222103322304280739126197855477396325694430320945925441261057578689384021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273008085937858546876613143510666936299072559636171523191395866158307558249794068850521099334665725100406070220852624819016362845627759177817590600524504025833620474167295 rfl
  have hInt118 : (2143360445769297480253176504123003316489693442348832471877167371345809092711038771339449850946085443222103322304280739126197855477396325694430320945925441261057578689384021 : Int) * 1099511627776 ≤ (836746883870 : Int) * 2816442795389213834451750965121279513634622974555390326465691385879412239324814303189668574979774936951338681321892133669991931332656577039965313564672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1543434709451355287575137821610612577335550414919218803274295519721104681075020234339147475645109211850932611101039508850975568487028817862147722964147495974166379525832704 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) + ((q11EdgeS004G007082P05LogUp - q11EdgeS004G007082P05LogDown) / q11EdgeS004G007082P05LogDown)) + ((q11EdgeS004G007082P05LogK : Rat) * L2.hi))) = N3.frac (836746883870) 1099511627776 := root129_rup_cert (836746883870 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G007082P05LogPositive.lo = N3.frac (209186720967) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G007082P05LogPositive.hi = N3.frac (418373441935) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (836746883868 : Int) * 274877906944 = (209186720967 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) + ((q11EdgeS004G007082P05LogK : Rat) * L2.lo))) = q11EdgeS004G007082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (836746883870 : Int) * 549755813888 = (418373441935 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P05LogY * q11EdgeS004G007082P05LogP6) / ((1 : Rat) - (q11EdgeS004G007082P05LogY ^ 2))))) + ((q11EdgeS004G007082P05LogUp - q11EdgeS004G007082P05LogDown) / q11EdgeS004G007082P05LogDown)) + ((q11EdgeS004G007082P05LogK : Rat) * L2.hi))) = q11EdgeS004G007082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G007082P05LogValue : QI := ⟨((209186720967 : Rat) / 274877906944), ((418373441935 : Rat) / 549755813888)⟩
theorem q11EdgeS004G007082P05LogValue_exact : logI q11EdgeS004G007082P05LogArgument = q11EdgeS004G007082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P05LogArgument q11EdgeS004G007082P05LogK q11EdgeS004G007082P05LogPositive q11EdgeS004G007082P05LogValue q11EdgeS004G007082P05LogK_exact q11EdgeS004G007082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P05LogArgument = N3.frac (25430692460732380097282697226953222481289) (11880993656205974713630991053308006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11880993656205974713630991053308006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11880993656205974713630991053308006249999 rfl
  have hInt7 : (0 : Int) * 11880993656205974713630991053308006250000 < (25430692460732380097282697226953222481289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25430692460732380097282697226953222481288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P05LogPositive.lo = N3.frac (209186720967) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G007082P05LogPositive.hi = N3.frac (418373441935) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G007082P05LogValue.lo = N3.frac (209186720967) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G007082P05LogValue.hi = N3.frac (418373441935) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (209186720967 : Int) * 274877906944 = (209186720967 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G007082P05LogPositive.lo = q11EdgeS004G007082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (418373441935 : Int) * 549755813888 = (418373441935 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G007082P05LogPositive.hi = q11EdgeS004G007082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P05AtanMagnitude : Rat := ((143913229833295884733 : Rat) / 68699888935000000000)
def q11EdgeS004G007082P05AtanReduced : Rat := ((68699888935000000000 : Rat) / 143913229833295884733)
def q11EdgeS004G007082P05AtanRatio : Rat := ((-6513451963295884733 : Rat) / 356526348601591769466)
def q11EdgeS004G007082P05AtanDown : Rat := ((-5021800071 : Rat) / 274877906944)
def q11EdgeS004G007082P05AtanUp : Rat := ((-20087200283 : Rat) / 1099511627776)
def q11EdgeS004G007082P05AtanIndex : Nat := 2
theorem q11EdgeS004G007082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P05AtanArgument = q11EdgeS004G007082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P05AtanArgument = N3.frac (143913229833295884733) (68699888935000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68699888935000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68699888934999999999 rfl
  have hInt5 : (0 : Int) * 68699888935000000000 ≤ (143913229833295884733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143913229833295884733 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P05AtanMagnitude = N3.frac (143913229833295884733) (68699888935000000000) := rfl
  have hInt8 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143913229833295884733 : Int) * 68699888935000000000 = (143913229833295884733 : Int) * 68699888935000000000 := rfl
  have hBridge11 : q11EdgeS004G007082P05AtanArgument = q11EdgeS004G007082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P05AtanMagnitude = q11EdgeS004G007082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P05AtanMagnitude = N3.frac (143913229833295884733) (68699888935000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68699888935000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68699888934999999999 rfl
  have hInt5 : (1 : Int) * 68699888935000000000 < (143913229833295884733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75213340898295884732 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 68699888935000000000 * (143913229833295884733 : Int) = (68699888935000000000 : Int) * 1 * (143913229833295884733 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P05AtanMagnitude) = N3.frac (68699888935000000000) (143913229833295884733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P05AtanReduced = N3.frac (68699888935000000000) (143913229833295884733) := rfl
  have hInt14 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68699888935000000000 : Int) * 143913229833295884733 = (68699888935000000000 : Int) * 143913229833295884733 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P05AtanMagnitude) = q11EdgeS004G007082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P05AtanIndex_exact : atIdx q11EdgeS004G007082P05AtanReduced = q11EdgeS004G007082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P05AtanReduced = N3.frac (68699888935000000000) (143913229833295884733) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (143913229833295884733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143913229833295884732 rfl
  have hInt12 : (1 : Int) * 143913229833295884733 ≤ (68699888935000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405685881646704115267 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (143913229833295884733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143913229833295884732 rfl
  have hInt24 : (3 : Int) * 143913229833295884733 ≤ (68699888935000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117859421980112345801 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (143913229833295884733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143913229833295884732 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (68699888935000000000 : Int) * 8 < (5 : Int) * 143913229833295884733 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169967037686479423664 rfl
  have hBridge37 : q11EdgeS004G007082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G007082P05AtanIndex]
theorem q11EdgeS004G007082P05AtanRatio_exact : (q11EdgeS004G007082P05AtanReduced - (q11EdgeS004G007082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P05AtanReduced * ((q11EdgeS004G007082P05AtanIndex : Rat) / 4)) = q11EdgeS004G007082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P05AtanReduced = N3.frac (68699888935000000000) (143913229833295884733) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G007082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G007082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (287826459666591769466 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((68699888935000000000 : Int) * 2 - (1 : Int) * 143913229833295884733) * (287826459666591769466 : Int) = (-6513451963295884733 : Int) * 143913229833295884733 * 2 := rfl
  have hBridge16 : (q11EdgeS004G007082P05AtanReduced - ((q11EdgeS004G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6513451963295884733) (287826459666591769466) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68699888935000000000 : Int) * (1 : Int) * (143913229833295884733 : Int) = (34349944467500000000 : Int) * 143913229833295884733 * 2 := rfl
  have hBridge22 : (q11EdgeS004G007082P05AtanReduced * ((q11EdgeS004G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (34349944467500000000) (143913229833295884733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 143913229833295884733 + (34349944467500000000 : Int) * 1) * (143913229833295884733 : Int) = (178263174300795884733 : Int) * 1 * 143913229833295884733 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P05AtanReduced * ((q11EdgeS004G007082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (178263174300795884733) (143913229833295884733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (287826459666591769466 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (143913229833295884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (356526348601591769466 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178263174300795884733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6513451963295884733 : Int) * 143913229833295884733 * (356526348601591769466 : Int) = (-6513451963295884733 : Int) * 287826459666591769466 * (178263174300795884733 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P05AtanReduced - ((q11EdgeS004G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P05AtanReduced * ((q11EdgeS004G007082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6513451963295884733) (356526348601591769466) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P05AtanRatio = N3.frac (-6513451963295884733) (356526348601591769466) := rfl
  have hInt35 : (356526348601591769466 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (356526348601591769466 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6513451963295884733 : Int) * 356526348601591769466 = (-6513451963295884733 : Int) * 356526348601591769466 := rfl
  have hBridge38 : ((q11EdgeS004G007082P05AtanReduced - ((q11EdgeS004G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P05AtanReduced * ((q11EdgeS004G007082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P05AtanDown_exact : rdn q11EdgeS004G007082P05AtanRatio = q11EdgeS004G007082P05AtanDown := by
  have hBridge1 : q11EdgeS004G007082P05AtanRatio = N3.frac (-6513451963295884733) (356526348601591769466) := rfl
  have hInt2 : 0 < (356526348601591769466 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20087200284 : Int) * 356526348601591769466 ≤ (-6513451963295884733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279135965766600584536 rfl
  have hInt4 : (-6513451963295884733 : Int) * 1099511627776 < ((-20087200284 : Int)+1) * 356526348601591769466 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77390382834991184929 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P05AtanRatio) = N3.frac (-20087200284) 1099511627776 := root129_rdn_cert (-20087200284 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20087200284 : Int) * 274877906944 = (-5021800071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P05AtanRatio) = q11EdgeS004G007082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P05AtanUp_exact : rup q11EdgeS004G007082P05AtanRatio = q11EdgeS004G007082P05AtanUp := by
  have hBridge1 : q11EdgeS004G007082P05AtanRatio = N3.frac (-6513451963295884733) (356526348601591769466) := rfl
  have hInt2 : 0 < (356526348601591769466 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20087200283 : Int)-1) * 356526348601591769466 < (-6513451963295884733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279135965766600584535 rfl
  have hInt4 : (-6513451963295884733 : Int) * 1099511627776 ≤ (-20087200283 : Int) * 356526348601591769466 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77390382834991184930 rfl
  have hBridge5 : (rup q11EdgeS004G007082P05AtanRatio) = N3.frac (-20087200283) 1099511627776 := root129_rup_cert (-20087200283 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P05AtanUp = N3.frac (-20087200283) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20087200283 : Int) * 1099511627776 = (-20087200283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P05AtanRatio) = q11EdgeS004G007082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P05AtanH0 : Rat := ((948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G007082P05AtanH1 : Rat := ((12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G007082P05AtanH2 : Rat := ((33206737886397964290111183097513947210317842493582832471290907492718637 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G007082P05AtanH3 : Rat := ((62782600711857738114629442397570864423745936295 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G007082P05AtanH4 : Rat := ((830909534701479697165127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G007082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P05AtanP1 : Rat := ((25218475953095605041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G007082P05AtanP2 : Rat := ((635971529396861285063897298469864611681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G007082P05AtanP3 : Rat := ((16038232720948180995203391718353790993682982050457211083921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G007082P05AtanP4 : Rat := ((404459786203382797683482134796266267989154532385242302615243029186136921645761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G007082P05AtanP5 : Rat := ((10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G007082P05AtanP6 : Rat := ((257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G007082P05AtanH6_exact : hsum (-q11EdgeS004G007082P05AtanDown ^ 2) 6 0 = q11EdgeS004G007082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge8 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (-25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P05AtanH5_exact : hsum (-q11EdgeS004G007082P05AtanDown ^ 2) 5 1 = q11EdgeS004G007082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge8 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (-25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25218475953095605041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH6)) = q11EdgeS004G007082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P05AtanDown ^ 2) 5 0 q11EdgeS004G007082P05AtanH6 q11EdgeS004G007082P05AtanH5 q11EdgeS004G007082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0861861aed032b4 : q11EdgeS004G007082P05AtanH4 = N3.frac (830909534701479697165127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanH4_exact : hsum (-q11EdgeS004G007082P05AtanDown ^ 2) 4 2 = q11EdgeS004G007082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge8 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (-25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P05AtanH4 = N3.frac (830909534701479697165127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f0861861aed032b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25218475953095605041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-25218475953095605041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH5) = N3.frac (-25218475953095605041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-25218475953095605041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830909534701479697165127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH5)) = N3.frac (830909534701479697165127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830909534701479697165127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830909534701479697165127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH5)) = q11EdgeS004G007082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P05AtanDown ^ 2) 4 1 q11EdgeS004G007082P05AtanH5 q11EdgeS004G007082P05AtanH4 q11EdgeS004G007082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f7824d259e201f4b : q11EdgeS004G007082P05AtanH3 = N3.frac (62782600711857738114629442397570864423745936295) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanH3_exact : hsum (-q11EdgeS004G007082P05AtanDown ^ 2) 3 3 = q11EdgeS004G007082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge8 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (-25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P05AtanH3 = N3.frac (62782600711857738114629442397570864423745936295) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f7824d259e201f4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P05AtanH4 = N3.frac (830909534701479697165127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f0861861aed032b4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25218475953095605041 : Int) * (830909534701479697165127 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-2328252457785235990734322600988796727845023 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH4) = N3.frac (-2328252457785235990734322600988796727845023) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-2328252457785235990734322600988796727845023 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62782600711857738114629442397570864423745936295 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH4)) = N3.frac (62782600711857738114629442397570864423745936295) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62782600711857738114629442397570864423745936295 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62782600711857738114629442397570864423745936295 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH4)) = q11EdgeS004G007082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P05AtanDown ^ 2) 3 2 q11EdgeS004G007082P05AtanH4 q11EdgeS004G007082P05AtanH3 q11EdgeS004G007082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54a1e599d6db6561 : q11EdgeS004G007082P05AtanH2 = N3.frac (33206737886397964290111183097513947210317842493582832471290907492718637) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanH2_exact : hsum (-q11EdgeS004G007082P05AtanDown ^ 2) 2 4 = q11EdgeS004G007082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge8 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (-25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P05AtanH2 = N3.frac (33206737886397964290111183097513947210317842493582832471290907492718637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_54a1e599d6db6561
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P05AtanH3 = N3.frac (62782600711857738114629442397570864423745936295) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f7824d259e201f4b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-25218475953095605041 : Int) * (62782600711857738114629442397570864423745936295 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-1583281506324787383715897938847555920623886997430565085748066863095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH3) = N3.frac (-1583281506324787383715897938847555920623886997430565085748066863095) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-1583281506324787383715897938847555920623886997430565085748066863095 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33206737886397964290111183097513947210317842493582832471290907492718637 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH3)) = N3.frac (33206737886397964290111183097513947210317842493582832471290907492718637) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33206737886397964290111183097513947210317842493582832471290907492718637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33206737886397964290111183097513947210317842493582832471290907492718637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH3)) = q11EdgeS004G007082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P05AtanDown ^ 2) 2 3 q11EdgeS004G007082P05AtanH3 q11EdgeS004G007082P05AtanH2 q11EdgeS004G007082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2fe4b2a957092511 : q11EdgeS004G007082P05AtanH1 = N3.frac (12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanH1_exact : hsum (-q11EdgeS004G007082P05AtanDown ^ 2) 1 5 = q11EdgeS004G007082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge8 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (-25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P05AtanH1 = N3.frac (12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2fe4b2a957092511
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P05AtanH2 = N3.frac (33206737886397964290111183097513947210317842493582832471290907492718637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_54a1e599d6db6561
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-25218475953095605041 : Int) * (33206737886397964290111183097513947210317842493582832471290907492718637 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-837423320868875839775426917359308147360108272332374490445507842407986368313204633491849117 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH2) = N3.frac (-837423320868875839775426917359308147360108272332374490445507842407986368313204633491849117) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-837423320868875839775426917359308147360108272332374490445507842407986368313204633491849117 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH2)) = N3.frac (12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH2)) = q11EdgeS004G007082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P05AtanDown ^ 2) 1 4 q11EdgeS004G007082P05AtanH2 q11EdgeS004G007082P05AtanH1 q11EdgeS004G007082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6408c26d492f267f : q11EdgeS004G007082P05AtanH0 = N3.frac (948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanH0_exact : hsum (-q11EdgeS004G007082P05AtanDown ^ 2) 0 6 = q11EdgeS004G007082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge8 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (-25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P05AtanH0 = N3.frac (948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6408c26d492f267f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P05AtanH1 = N3.frac (12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2fe4b2a957092511
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-25218475953095605041 : Int) * (12545629344257827663894299159849691547634964980165170180447288644495764847437214496189252288809 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-105460550644872203660588374141611699359781137896180486814574958249046684014877986490672420873071315106269309428723 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH1) = N3.frac (-105460550644872203660588374141611699359781137896180486814574958249046684014877986490672420873071315106269309428723) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-105460550644872203660588374141611699359781137896180486814574958249046684014877986490672420873071315106269309428723 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH1)) = N3.frac (948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P05AtanDown ^ 2)) * q11EdgeS004G007082P05AtanH1)) = q11EdgeS004G007082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P05AtanDown ^ 2) 0 5 q11EdgeS004G007082P05AtanH1 q11EdgeS004G007082P05AtanH0 q11EdgeS004G007082P05AtanH1_exact hBridge33
theorem q11EdgeS004G007082P05AtanP0_exact : (q11EdgeS004G007082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_334f758862216d2e : q11EdgeS004G007082P05AtanP1 = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanP1_exact : (q11EdgeS004G007082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P05AtanP1 = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_334f758862216d2e
  have hBridge2 : q11EdgeS004G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge10 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25218475953095605041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P05AtanP0 * (q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25218475953095605041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (25218475953095605041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P05AtanP0 * (q11EdgeS004G007082P05AtanDown ^ 2)) = q11EdgeS004G007082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05AtanDown ^ 2) 0 q11EdgeS004G007082P05AtanP0 q11EdgeS004G007082P05AtanP1 q11EdgeS004G007082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a62ab8f5c8e547f : q11EdgeS004G007082P05AtanP2 = N3.frac (635971529396861285063897298469864611681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanP2_exact : (q11EdgeS004G007082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P05AtanP2 = N3.frac (635971529396861285063897298469864611681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1a62ab8f5c8e547f
  have hBridge2 : q11EdgeS004G007082P05AtanP1 = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_334f758862216d2e
  have hBridge3 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge10 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25218475953095605041 : Int) * (25218475953095605041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (635971529396861285063897298469864611681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P05AtanP1 * (q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (635971529396861285063897298469864611681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (635971529396861285063897298469864611681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (635971529396861285063897298469864611681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P05AtanP1 * (q11EdgeS004G007082P05AtanDown ^ 2)) = q11EdgeS004G007082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05AtanDown ^ 2) 1 q11EdgeS004G007082P05AtanP1 q11EdgeS004G007082P05AtanP2 q11EdgeS004G007082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3dcdd3fef0b24689 : q11EdgeS004G007082P05AtanP3 = N3.frac (16038232720948180995203391718353790993682982050457211083921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanP3_exact : (q11EdgeS004G007082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P05AtanP3 = N3.frac (16038232720948180995203391718353790993682982050457211083921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3dcdd3fef0b24689
  have hBridge2 : q11EdgeS004G007082P05AtanP2 = N3.frac (635971529396861285063897298469864611681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1a62ab8f5c8e547f
  have hBridge3 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge10 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (635971529396861285063897298469864611681 : Int) * (25218475953095605041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (16038232720948180995203391718353790993682982050457211083921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P05AtanP2 * (q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (16038232720948180995203391718353790993682982050457211083921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16038232720948180995203391718353790993682982050457211083921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (16038232720948180995203391718353790993682982050457211083921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P05AtanP2 * (q11EdgeS004G007082P05AtanDown ^ 2)) = q11EdgeS004G007082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05AtanDown ^ 2) 2 q11EdgeS004G007082P05AtanP2 q11EdgeS004G007082P05AtanP3 q11EdgeS004G007082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d655c69fbe7136f : q11EdgeS004G007082P05AtanP4 = N3.frac (404459786203382797683482134796266267989154532385242302615243029186136921645761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanP4_exact : (q11EdgeS004G007082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P05AtanP4 = N3.frac (404459786203382797683482134796266267989154532385242302615243029186136921645761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6d655c69fbe7136f
  have hBridge2 : q11EdgeS004G007082P05AtanP3 = N3.frac (16038232720948180995203391718353790993682982050457211083921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3dcdd3fef0b24689
  have hBridge3 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge10 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16038232720948180995203391718353790993682982050457211083921 : Int) * (25218475953095605041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (404459786203382797683482134796266267989154532385242302615243029186136921645761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P05AtanP3 * (q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (404459786203382797683482134796266267989154532385242302615243029186136921645761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (404459786203382797683482134796266267989154532385242302615243029186136921645761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (404459786203382797683482134796266267989154532385242302615243029186136921645761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P05AtanP3 * (q11EdgeS004G007082P05AtanDown ^ 2)) = q11EdgeS004G007082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05AtanDown ^ 2) 3 q11EdgeS004G007082P05AtanP3 q11EdgeS004G007082P05AtanP4 q11EdgeS004G007082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_70061883ac52b820 : q11EdgeS004G007082P05AtanP5 = N3.frac (10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanP5_exact : (q11EdgeS004G007082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P05AtanP5 = N3.frac (10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_70061883ac52b820
  have hBridge2 : q11EdgeS004G007082P05AtanP4 = N3.frac (404459786203382797683482134796266267989154532385242302615243029186136921645761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6d655c69fbe7136f
  have hBridge3 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge10 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (404459786203382797683482134796266267989154532385242302615243029186136921645761 : Int) * (25218475953095605041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P05AtanP4 * (q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P05AtanP4 * (q11EdgeS004G007082P05AtanDown ^ 2)) = q11EdgeS004G007082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05AtanDown ^ 2) 4 q11EdgeS004G007082P05AtanP4 q11EdgeS004G007082P05AtanP5 q11EdgeS004G007082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7067c1091a062237 : q11EdgeS004G007082P05AtanP6 = N3.frac (257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanP6_exact : (q11EdgeS004G007082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P05AtanP6 = N3.frac (257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7067c1091a062237
  have hBridge2 : q11EdgeS004G007082P05AtanP5 = N3.frac (10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_70061883ac52b820
  have hBridge3 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5021800071 : Int) * (-5021800071 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25218475953095605041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P05AtanDown ^ 2) = (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanDown) := pow_two q11EdgeS004G007082P05AtanDown
  have hBridge10 : (q11EdgeS004G007082P05AtanDown ^ 2) = N3.frac (25218475953095605041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10199859392364198645077583968375969447989511802956212847204882260917935836519373779910789767881201 : Int) * (25218475953095605041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P05AtanP5 * (q11EdgeS004G007082P05AtanDown ^ 2)) = N3.frac (257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P05AtanP5 * (q11EdgeS004G007082P05AtanDown ^ 2)) = q11EdgeS004G007082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P05AtanDown ^ 2) 5 q11EdgeS004G007082P05AtanP5 q11EdgeS004G007082P05AtanP6 q11EdgeS004G007082P05AtanP5_exact hBridge19
def q11EdgeS004G007082P05AtanSeries : QI := ⟨((-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271 : Rat) / (5005 * 2 ^ 494)), ((-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G007082P05AtanShifted : QI := ⟨((10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513 : Rat) / (477313995361328125 * 2 ^ 494)), ((2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS004G007082P05AtanPositive : QI := ⟨((5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501 : Rat) / (95462799072265625 * 2 ^ 494)), ((27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G007082P05AtanValue : QI := ⟨((1237407854829 : Rat) / 1099511627776), ((1237407854831 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2669282c35241a53 : q11EdgeS004G007082P05AtanSeries.lo = N3.frac (-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccf95270eea96e6b : q11EdgeS004G007082P05AtanSeries.hi = N3.frac (-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanSeries_exact : atser q11EdgeS004G007082P05AtanRatio = q11EdgeS004G007082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P05AtanRatio q11EdgeS004G007082P05AtanDown q11EdgeS004G007082P05AtanUp q11EdgeS004G007082P05AtanH0 q11EdgeS004G007082P05AtanP6 q11EdgeS004G007082P05AtanSeries
    q11EdgeS004G007082P05AtanDown_exact q11EdgeS004G007082P05AtanUp_exact q11EdgeS004G007082P05AtanH0_exact q11EdgeS004G007082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P05AtanDown = N3.frac (-5021800071) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G007082P05AtanUp = N3.frac (-20087200283) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P05AtanH0 = N3.frac (948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6408c26d492f267f
  have hBridge7 : q11EdgeS004G007082P05AtanP6 = N3.frac (257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7067c1091a062237
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5021800071 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5021800070 rfl
  have hBridge11 : q11EdgeS004G007082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-5021800071 : Int) * (948005313550097283841803814035564095485371445057678629960691235081413633442636752350665109337295211291803216707329037 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-4760693150894255802053677546091866571233489102252023143031781971540920675202601217381779462967251855013137395378893344226961627 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanH0) = N3.frac (-4760693150894255802053677546091866571233489102252023143031781971540920675202601217381779462967251855013137395378893344226961627) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G007082P05AtanDown) = N3.frac (5021800071) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5021800071) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5021800071 : Int) * (257224908811292893324405447424222484850663714861550712642677599211616986103615998840584770274073215211360215704734241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1291732065331519177298294701907747241542859467688859123919098965351007724839944836334384517043859561607607011232609726489931111 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G007082P05AtanDown) * q11EdgeS004G007082P05AtanP6) = N3.frac (1291732065331519177298294701907747241542859467688859123919098965351007724839944836334384517043859561607607011232609726489931111) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1291732065331519177298294701907747241542859467688859123919098965351007724839944836334384517043859561607607011232609726489931111 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1291732065331519177298294701907747241542859467688859123919098965351007724839944836334384517043859561607607011232609726489931111 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G007082P05AtanDown) * q11EdgeS004G007082P05AtanP6) / (13 : Rat)) = N3.frac (1291732065331519177298294701907747241542859467688859123919098965351007724839944836334384517043859561607607011232609726489931111) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-4760693150894255802053677546091866571233489102252023143031781971540920675202601217381779462967251855013137395378893344226961627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1291732065331519177298294701907747241542859467688859123919098965351007724839944836334384517043859561607607011232609726489931111 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanH0) - (((-q11EdgeS004G007082P05AtanDown) * q11EdgeS004G007082P05AtanP6) / (13 : Rat))) = N3.frac (-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-4760693150894255802053677546091866571233489102252023143031781971540920675202601217381779462967251855013137395378893344226961627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1291732065331519177298294701907747241542859467688859123919098965351007724839944836334384517043859561607607011232609726489931111 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-4676201456370104115208091795101875972517690922025784496060101195179981914380546140325962332487188638324706083127508652878152564621508189231040399947801 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanH0) + (((-q11EdgeS004G007082P05AtanDown) * q11EdgeS004G007082P05AtanP6) / (13 : Rat))) = N3.frac (-4676201456370104115208091795101875972517690922025784496060101195179981914380546140325962332487188638324706083127508652878152564621508189231040399947801) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-20087200283 : Int) * 274877906944 - (-5021800071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G007082P05AtanUp - q11EdgeS004G007082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-4676201456370104115208091795101875972517690922025784496060101195179981914380546140325962332487188638324706083127508652878152564621508189231040399947801 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanH0) + (((-q11EdgeS004G007082P05AtanDown) * q11EdgeS004G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P05AtanUp - q11EdgeS004G007082P05AtanDown)) = N3.frac (-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G007082P05AtanSeries.lo = N3.frac (-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2669282c35241a53
  have hBridge53 : q11EdgeS004G007082P05AtanSeries.hi = N3.frac (-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ccf95270eea96e6b
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanH0) - (((-q11EdgeS004G007082P05AtanDown) * q11EdgeS004G007082P05AtanP6) / (13 : Rat))) = q11EdgeS004G007082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G007082P05AtanDown * q11EdgeS004G007082P05AtanH0) + (((-q11EdgeS004G007082P05AtanDown) * q11EdgeS004G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P05AtanUp - q11EdgeS004G007082P05AtanDown)) = q11EdgeS004G007082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1a28020dafe4778e : q11EdgeS004G007082P05AtanShifted.lo = N3.frac (10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f56519d95fd3a10f : q11EdgeS004G007082P05AtanShifted.hi = N3.frac (2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanShifted_exact : atanS q11EdgeS004G007082P05AtanReduced = q11EdgeS004G007082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P05AtanReduced q11EdgeS004G007082P05AtanRatio q11EdgeS004G007082P05AtanIndex q11EdgeS004G007082P05AtanSeries q11EdgeS004G007082P05AtanShifted
    q11EdgeS004G007082P05AtanIndex_exact q11EdgeS004G007082P05AtanRatio_exact q11EdgeS004G007082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P05AtanSeries.lo = N3.frac (-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2669282c35241a53
  have hBridge9 : q11EdgeS004G007082P05AtanSeries.hi = N3.frac (-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ccf95270eea96e6b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-4676201456370104115209086428792181242284210608946253461436089196970102335905963846529282608435315395848683559205632424740590422020157298720437646903271 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G007082P05AtanSeries.lo) = N3.frac (10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-4676201456137283135041722995921116570375005309581626095404739474110614973779003763557478709687343120960073337807085201957233382505838385637362553337881 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G007082P05AtanSeries.hi) = N3.frac (2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P05AtanShifted.lo = N3.frac (10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a28020dafe4778e
  have hBridge21 : q11EdgeS004G007082P05AtanShifted.hi = N3.frac (2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f56519d95fd3a10f
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G007082P05AtanSeries.lo) = q11EdgeS004G007082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G007082P05AtanSeries.hi) = q11EdgeS004G007082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a99af4b3f8d9378b : q11EdgeS004G007082P05AtanPositive.lo = N3.frac (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b912e720b9038ff2 : q11EdgeS004G007082P05AtanPositive.hi = N3.frac (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P05AtanPositive_exact : atanP q11EdgeS004G007082P05AtanMagnitude = q11EdgeS004G007082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P05AtanMagnitude q11EdgeS004G007082P05AtanReduced q11EdgeS004G007082P05AtanShifted q11EdgeS004G007082P05AtanPositive
    q11EdgeS004G007082P05AtanReduced_exact q11EdgeS004G007082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P05AtanMagnitude = N3.frac (143913229833295884733) (68699888935000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68699888935000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68699888934999999999 rfl
  have hInt7 : (1 : Int) * 68699888935000000000 < (143913229833295884733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75213340898295884732 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P05AtanShifted.lo = N3.frac (10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a28020dafe4778e
  have hBridge24 : q11EdgeS004G007082P05AtanShifted.hi = N3.frac (2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f56519d95fd3a10f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) - (2174618914375992043177079248481264567077116497198648798450863356283272351601170368096604795089177243045282662405218663835270727532882061345464518914918530792718629131 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P05AtanShifted.hi) = N3.frac (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (10873094571857756676950368852140458211210741508813302032302721302608297400892774619257052099106457161949543924128843005768165058607290745602404821630027363166490829513 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P05AtanShifted.lo) = N3.frac (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P05AtanPositive.lo = N3.frac (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a99af4b3f8d9378b
  have hBridge46 : q11EdgeS004G007082P05AtanPositive.hi = N3.frac (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b912e720b9038ff2
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P05AtanShifted.hi) = q11EdgeS004G007082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P05AtanShifted.lo) = q11EdgeS004G007082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P05AtanValue_exact : atanI q11EdgeS004G007082P05AtanArgument = q11EdgeS004G007082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P05AtanArgument q11EdgeS004G007082P05AtanMagnitude q11EdgeS004G007082P05AtanPositive q11EdgeS004G007082P05AtanValue
    q11EdgeS004G007082P05AtanMagnitude_exact q11EdgeS004G007082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P05AtanArgument = N3.frac (143913229833295884733) (68699888935000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68699888935000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68699888934999999999 rfl
  have hInt7 : (0 : Int) * 68699888935000000000 ≤ (143913229833295884733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143913229833295884733 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P05AtanPositive.lo = N3.frac (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a99af4b3f8d9378b
  have hBridge10 : q11EdgeS004G007082P05AtanPositive.hi = N3.frac (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b912e720b9038ff2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1237407854829 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1082127369488426347952158023588416292897927847620984617530387619185561559771008299888187708514826580285082381559399999422106588925886577822083649557269877847832395776 rfl
  have hInt13 : (5494966690576613830160298401682107279641616288295124608255980525414056915988313175341977475486679704683601831236453568054238505127163858936178743252394483391214880501 : Int) * 1099511627776 < ((1237407854829 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3800482472490180251443121393634957882186988934890946823110262562978496425476781365331228555807916330857084427897675046700305010535000255914785828842730122152167604223 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P05AtanPositive.lo) = N3.frac (1237407854829) 1099511627776 := root129_rdn_cert (1237407854829 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1237407854831 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5410637008601015495875820333095084466170029505196264821115498461286867530826147195942681117664467566615727101652426553611192250680145291805411517982910381100244140031 rfl
  have hInt17 : (27474833452905272689858584644725866187367804404086149355608621025441147223070659352489960703404022318325363950687586726457935274929365731958871779193059878596598455607 : Int) * 1099511627776 ≤ (1237407854831 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19002412201292017501100576753021786409254554407363392382087752449533422395412801130154400203949246989095106945632948677000865746624288876878935874017089618899755859968 rfl
  have hBridge18 : (rup q11EdgeS004G007082P05AtanPositive.hi) = N3.frac (1237407854831) 1099511627776 := root129_rup_cert (1237407854831 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P05AtanValue.lo = N3.frac (1237407854829) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082P05AtanValue.hi = N3.frac (1237407854831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1237407854829 : Int) * 1099511627776 = (1237407854829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P05AtanPositive.lo) = q11EdgeS004G007082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1237407854831 : Int) * 1099511627776 = (1237407854831 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P05AtanPositive.hi) = q11EdgeS004G007082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P05 : EV := ⟨⟨((-119403830899 : Rat) / 1099511627776), ((-119403830895 : Rat) / 1099511627776)⟩, ⟨((209186720967 : Rat) / 549755813888), ((418373441935 : Rat) / 1099511627776)⟩, ⟨((1237407854829 : Rat) / 1099511627776), ((1237407854831 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082P05AtU_exact : edge q11EdgeS004G007082P05U q11EdgeS004G007082Y = q11EdgeS004G007082P05 := by
  refine q11Edge082_exact q11EdgeS004G007082P05U q11EdgeS004G007082Y q11EdgeS004G007082P05LogArgument q11EdgeS004G007082P05AtanArgument q11EdgeS004G007082P05LogValue q11EdgeS004G007082P05AtanValue q11EdgeS004G007082P05
    q11EdgeS004G007082P05LogArgument_exact q11EdgeS004G007082P05AtanArgument_exact q11EdgeS004G007082P05LogValue_exact q11EdgeS004G007082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P05U = N3.frac (143913229833295884733) (108999970900023522500) := rfl
  have hBridge5 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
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
  have hInt17 : 0 < (108999970900023522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108999970900023522499 rfl
  have hInt18 : (0 : Int) * 108999970900023522500 ≤ (143913229833295884733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143913229833295884733 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P05LogValue.lo = N3.frac (209186720967) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G007082P05LogValue.hi = N3.frac (418373441935) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (209186720967 : Int) * (549755813888 : Int) = (209186720967 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.lo) = N3.frac (209186720967) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (418373441935 : Int) * (1099511627776 : Int) = (418373441935 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.hi) = N3.frac (418373441935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P05AtanValue.lo = N3.frac (1237407854829) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082P05AtanValue.hi = N3.frac (1237407854831) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((209186720967 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-340569092921 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.lo) - (1 : Rat)) = N3.frac (-340569092921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (143913229833295884733 : Int) * (-340569092921 : Int) * (59923367715910747490332180480000 : Int) = (-49012398143656975507319982275093 : Int) * 108999970900023522500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.lo) - (1 : Rat))) = N3.frac (-49012398143656975507319982275093) (59923367715910747490332180480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1237407854829 : Int) * (374521048224442171814576128 : Int) = (265655569356402823178484375 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P05AtanValue.lo) = N3.frac (265655569356402823178484375) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-49012398143656975507319982275093 : Int) * 374521048224442171814576128 + (265655569356402823178484375 : Int) * 59923367715910747490332180480000) * (59923367715910747490332180480000 : Int) = (-6507507046632523798762482275093 : Int) * 59923367715910747490332180480000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P05AtanValue.lo)) = N3.frac (-6507507046632523798762482275093) (59923367715910747490332180480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((418373441935 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-681138185841 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.hi) - (1 : Rat)) = N3.frac (-681138185841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (119846735431821494980664360960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (143913229833295884733 : Int) * (-681138185841 : Int) * (119846735431821494980664360960000 : Int) = (-98024796287170037784806668665453 : Int) * 108999970900023522500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.hi) - (1 : Rat))) = N3.frac (-98024796287170037784806668665453) (119846735431821494980664360960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1237407854831 : Int) * (374521048224442171814576128 : Int) = (265655569356832197484328125 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P05AtanValue.hi) = N3.frac (265655569356832197484328125) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (119846735431821494980664360960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (119846735431821494980664360960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-98024796287170037784806668665453 : Int) * 374521048224442171814576128 + (265655569356832197484328125 : Int) * 119846735431821494980664360960000) * (119846735431821494980664360960000 : Int) = (-13015014092983734589821668665453 : Int) * 119846735431821494980664360960000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P05AtanValue.hi)) = N3.frac (-13015014092983734589821668665453) (119846735431821494980664360960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59923367715910747490332180480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-119403830899 : Int) * 59923367715910747490332180480000 ≤ (-6507507046632523798762482275093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42486183831916374686016399736832 rfl
  have hInt80 : (-6507507046632523798762482275093 : Int) * 1099511627776 < ((-119403830899 : Int)+1) * 59923367715910747490332180480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17437183883994372804315780743167 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P05AtanValue.lo))) = N3.frac (-119403830899) 1099511627776 := root129_rdn_cert (-119403830899 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (119846735431821494980664360960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-119403830895 : Int)-1) * 119846735431821494980664360960000 < (-13015014092983734589821668665453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34739084382781549892982613737471 rfl
  have hInt84 : (-13015014092983734589821668665453 : Int) * 1099511627776 ≤ (-119403830895 : Int) * 119846735431821494980664360960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85107651049039945087681747222528 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P05AtanValue.hi))) = N3.frac (-119403830895) 1099511627776 := root129_rup_cert (-119403830895 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P05.g.lo = N3.frac (-119403830899) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-119403830899 : Int) * 1099511627776 = (-119403830899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P05AtanValue.lo))) = q11EdgeS004G007082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P05.g.hi = N3.frac (-119403830895) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-119403830895 : Int) * 1099511627776 = (-119403830895 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P05AtanValue.hi))) = q11EdgeS004G007082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P05.l.lo = N3.frac (209186720967) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (209186720967 : Int) * 549755813888 = (209186720967 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.lo) = q11EdgeS004G007082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P05.l.hi = N3.frac (418373441935) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (418373441935 : Int) * 1099511627776 = (418373441935 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P05LogValue.hi) = q11EdgeS004G007082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P05.a.lo = N3.frac (1237407854829) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1237407854829 : Int) * 1099511627776 = (1237407854829 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082P05AtanValue.lo = q11EdgeS004G007082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P05.a.hi = N3.frac (1237407854831) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1237407854831 : Int) * 1099511627776 = (1237407854831 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082P05AtanValue.hi = q11EdgeS004G007082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P05_exact : edge (q11EdgeS004G007082X - pinnedEdge 5) q11EdgeS004G007082Y = q11EdgeS004G007082P05 := by
  rw [q11EdgeS004G007082P05U_exact]
  exact q11EdgeS004G007082P05AtU_exact

end Li2Lean.P0.Q11Data
end
