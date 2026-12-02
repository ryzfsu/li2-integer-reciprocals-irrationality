/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G011.Coordinates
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
def q11EdgeS002G011082P07U : Rat := ((12452136052654015867 : Rat) / 9813880820534805625)
def q11EdgeS002G011082P07LogArgument : Rat := ((157526965208049824274170812484787761689 : Rat) / 96312256759660909731517242056531640625)
def q11EdgeS002G011082P07AtanArgument : Rat := ((12452136052654015867 : Rat) / 1572028286718750000)
theorem q11EdgeS002G011082P07U_exact : q11EdgeS002G011082X - pinnedEdge 7 = q11EdgeS002G011082P07U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9813880820534805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (36 : Int) * 78511046564278445000) * (9813880820534805625 : Int) = (12452136052654015867 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 7) = N3.frac (12452136052654015867) (9813880820534805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P07U = N3.frac (12452136052654015867) (9813880820534805625) := rfl
  have hInt9 : (9813880820534805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9813880820534805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12452136052654015867 : Int) * 9813880820534805625 = (12452136052654015867 : Int) * 9813880820534805625 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 7) = q11EdgeS002G011082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P07LogArgument_exact : q11EdgeS002G011082P07U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P07LogArgument := by
  have hBridge1 : q11EdgeS002G011082P07U = N3.frac (12452136052654015867) (9813880820534805625) := rfl
  have hInt2 : (9813880820534805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9813880820534805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12452136052654015867 : Int) * (12452136052654015867 : Int) * (96312256759660909731517242056531640625 : Int) = (155055692273805935816529210922287761689 : Int) * 9813880820534805625 * 9813880820534805625 := rfl
  have hBridge6 : (q11EdgeS002G011082P07U * q11EdgeS002G011082P07U) = N3.frac (155055692273805935816529210922287761689) (96312256759660909731517242056531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07U ^ 2) = (q11EdgeS002G011082P07U * q11EdgeS002G011082P07U) := pow_two q11EdgeS002G011082P07U
  have hBridge8 : (q11EdgeS002G011082P07U ^ 2) = N3.frac (155055692273805935816529210922287761689) (96312256759660909731517242056531640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt10 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2515245258750000 : Int) * (2515245258750000 : Int) * (246559377304731928912684139664721 : Int) = (6326458711664354451562500000000 : Int) * 15702209312855689 * 15702209312855689 := rfl
  have hBridge14 : (q11EdgeS002G011082Y * q11EdgeS002G011082Y) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G011082Y ^ 2) = (q11EdgeS002G011082Y * q11EdgeS002G011082Y) := pow_two q11EdgeS002G011082Y
  have hBridge16 : (q11EdgeS002G011082Y ^ 2) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := hBridge15.trans hBridge14
  have hInt17 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((155055692273805935816529210922287761689 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 96312256759660909731517242056531640625) * (96312256759660909731517242056531640625 : Int) = (157526965208049824274170812484787761689 : Int) * 96312256759660909731517242056531640625 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P07U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (157526965208049824274170812484787761689) (96312256759660909731517242056531640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P07LogArgument = N3.frac (157526965208049824274170812484787761689) (96312256759660909731517242056531640625) := rfl
  have hInt23 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157526965208049824274170812484787761689 : Int) * 96312256759660909731517242056531640625 = (157526965208049824274170812484787761689 : Int) * 96312256759660909731517242056531640625 := rfl
  have hBridge26 : ((q11EdgeS002G011082P07U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P07AtanArgument_exact : q11EdgeS002G011082P07U / q11EdgeS002G011082Y = q11EdgeS002G011082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P07U = N3.frac (12452136052654015867) (9813880820534805625) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (9813880820534805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1572028286718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12452136052654015867 : Int) * 15702209312855689 * (1572028286718750000 : Int) = (12452136052654015867 : Int) * 9813880820534805625 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P07U / q11EdgeS002G011082Y) = N3.frac (12452136052654015867) (1572028286718750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P07AtanArgument = N3.frac (12452136052654015867) (1572028286718750000) := rfl
  have hInt10 : (1572028286718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1572028286718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12452136052654015867 : Int) * 1572028286718750000 = (12452136052654015867 : Int) * 1572028286718750000 := rfl
  have hBridge13 : (q11EdgeS002G011082P07U / q11EdgeS002G011082Y) = q11EdgeS002G011082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P07LogK : Int := 1
def q11EdgeS002G011082P07LogDown : Rat := ((449586417559 : Rat) / 549755813888)
def q11EdgeS002G011082P07LogUp : Rat := ((899172835119 : Rat) / 1099511627776)
def q11EdgeS002G011082P07LogY : Rat := ((-100169396329 : Rat) / 999342231447)
theorem q11EdgeS002G011082P07LogK_exact : logRed q11EdgeS002G011082P07LogArgument = q11EdgeS002G011082P07LogK := by
  have hBridge1 : q11EdgeS002G011082P07LogArgument = N3.frac (157526965208049824274170812484787761689) (96312256759660909731517242056531640625) := rfl
  have hInt2 : (96312256759660909731517242056531640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13514880518234901191547880768016399291 : Int) * 157526965208049824274170812484787761689 + (22104747462200730633531759364121157252 : Int) * 96312256759660909731517242056531640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P07LogArgument.num = (157526965208049824274170812484787761689 : Int) ∧ q11EdgeS002G011082P07LogArgument.den = (96312256759660909731517242056531640625 : Nat) := N3.canonical hInt2 (-13514880518234901191547880768016399291) (22104747462200730633531759364121157252) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 157526965208049824274170812484787761689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157526965208049824274170812484787761689 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157526965208049824274170812484787761689 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96312256759660909731517242056531640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96312256759660909731517242056531640625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96312256759660909731517242056531640625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157526965208049824274170812484787761689 : Int) * 1 * (96312256759660909731517242056531640625 : Int) = (157526965208049824274170812484787761689 : Int) * 96312256759660909731517242056531640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P07LogArgument / pow2z (0 : Int)) = N3.frac (157526965208049824274170812484787761689) (96312256759660909731517242056531640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96312256759660909731517242056531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96312256759660909731517242056531640624 rfl
  have hInt41 : (4 : Int) * 96312256759660909731517242056531640625 < (157526965208049824274170812484787761689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87331868585505833896443469228236722566 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G011082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157526965208049824274170812484787761689 : Int) - (Nat.log2 96312256759660909731517242056531640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G011082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G011082P07LogDown_exact : rdn (q11EdgeS002G011082P07LogArgument / pow2z q11EdgeS002G011082P07LogK) = q11EdgeS002G011082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogArgument = N3.frac (157526965208049824274170812484787761689) (96312256759660909731517242056531640625) := rfl
  have hInt10 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192624513519321819463034484113063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157526965208049824274170812484787761689 : Int) * 1 * (192624513519321819463034484113063281250 : Int) = (157526965208049824274170812484787761689 : Int) * 96312256759660909731517242056531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P07LogArgument / pow2z q11EdgeS002G011082P07LogK) = N3.frac (157526965208049824274170812484787761689) (192624513519321819463034484113063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192624513519321819463034484113063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899172835118 : Int) * 192624513519321819463034484113063281250 ≤ (157526965208049824274170812484787761689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122060506989438268473814831249650136164 rfl
  have hInt18 : (157526965208049824274170812484787761689 : Int) * 1099511627776 < ((899172835118 : Int)+1) * 192624513519321819463034484113063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70564006529883550989219652863413145085 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P07LogArgument / pow2z q11EdgeS002G011082P07LogK)) = N3.frac (899172835118) 1099511627776 := root129_rdn_cert (899172835118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P07LogDown = N3.frac (449586417559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899172835118 : Int) * 549755813888 = (449586417559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P07LogArgument / pow2z q11EdgeS002G011082P07LogK)) = q11EdgeS002G011082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P07LogUp_exact : rup (q11EdgeS002G011082P07LogArgument / pow2z q11EdgeS002G011082P07LogK) = q11EdgeS002G011082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogArgument = N3.frac (157526965208049824274170812484787761689) (96312256759660909731517242056531640625) := rfl
  have hInt10 : (96312256759660909731517242056531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192624513519321819463034484113063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157526965208049824274170812484787761689 : Int) * 1 * (192624513519321819463034484113063281250 : Int) = (157526965208049824274170812484787761689 : Int) * 96312256759660909731517242056531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P07LogArgument / pow2z q11EdgeS002G011082P07LogK) = N3.frac (157526965208049824274170812484787761689) (192624513519321819463034484113063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192624513519321819463034484113063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899172835119 : Int)-1) * 192624513519321819463034484113063281250 < (157526965208049824274170812484787761689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122060506989438268473814831249650136163 rfl
  have hInt18 : (157526965208049824274170812484787761689 : Int) * 1099511627776 ≤ (899172835119 : Int) * 192624513519321819463034484113063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70564006529883550989219652863413145086 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P07LogArgument / pow2z q11EdgeS002G011082P07LogK)) = N3.frac (899172835119) 1099511627776 := root129_rup_cert (899172835119 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P07LogUp = N3.frac (899172835119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899172835119 : Int) * 1099511627776 = (899172835119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P07LogArgument / pow2z q11EdgeS002G011082P07LogK)) = q11EdgeS002G011082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P07LogY_exact : logCoordinate q11EdgeS002G011082P07LogDown = q11EdgeS002G011082P07LogY := by
  have hBridge1 : q11EdgeS002G011082P07LogDown = N3.frac (449586417559) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((449586417559 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-100169396329 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P07LogDown - (1 : Rat)) = N3.frac (-100169396329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((449586417559 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999342231447 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P07LogDown + (1 : Rat)) = N3.frac (999342231447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100169396329 : Int) * 549755813888 * (999342231447 : Int) = (-100169396329 : Int) * 549755813888 * (999342231447 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P07LogDown - (1 : Rat)) / (q11EdgeS002G011082P07LogDown + (1 : Rat))) = N3.frac (-100169396329) (999342231447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P07LogDown = ((q11EdgeS002G011082P07LogDown - (1 : Rat)) / (q11EdgeS002G011082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P07LogDown = N3.frac (-100169396329) (999342231447) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt23 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100169396329 : Int) * 999342231447 = (-100169396329 : Int) * 999342231447 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P07LogDown = q11EdgeS002G011082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P07LogH0 : Rat := ((18274465515345063183600575394151118769637452851349269941471812198338094571129168896586565691450376534579224697968457864348 : Rat) / 18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565)
def q11EdgeS002G011082P07LogH1 : Rat := ((6115938570428086264845715142583030514199250087750151863134031422503865418920150683576049466109663 : Rat) / 18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285)
def q11EdgeS002G011082P07LogH2 : Rat := ((3678636243561413947170793138890778748182861092168080246564365524182734048 : Rat) / 18261097669559269227637773069609922784538673357104810801467872660492792365)
def q11EdgeS002G011082P07LogH3 : Rat := ((526548773468075036590036153426871008467271131515 : Rat) / 3657028908891027692751896441511680600854375391097)
def q11EdgeS002G011082P07LogH4 : Rat := ((410216260101348480775484 : Rat) / 3661844617029387490950633)
def q11EdgeS002G011082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P07LogP1 : Rat := ((10033907960916278676241 : Rat) / 998684895553469315713809)
def q11EdgeS002G011082P07LogP2 : Rat := ((100679308968139073407065232169253959297890081 : Rat) / 997371520606643916205062665866821982051193288481)
def q11EdgeS002G011082P07LogP3 : Rat := ((1010206919754960338992361263128939426129394641636963577203004265521 : Rat) / 996059872885051048780242167433268515520291274023898770989156690572334129)
def q11EdgeS002G011082P07LogP4 : Rat := ((10136323254302008854062325228810497208188196183774592196145094603539416200899858358186561 : Rat) / 994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361)
def q11EdgeS002G011082P07LogP5 : Rat := ((101706934595761727738169153330697757984762218683381210067924737357620628698458856932907137112369141738396197201 : Rat) / 993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049)
def q11EdgeS002G011082P07LogP6 : Rat := ((1020518020720804877611302785772329429060250682549583956999340855920549812997728994188896165199898302692364521188238589053720669401441 : Rat) / 992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641)
theorem q11EdgeS002G011082P07LogH6_exact : hsum (q11EdgeS002G011082P07LogY ^ 2) 6 0 = q11EdgeS002G011082P07LogH6 := by
  have hBridge1 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt2 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge6 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge8 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P07LogH5_exact : hsum (q11EdgeS002G011082P07LogY ^ 2) 5 1 = q11EdgeS002G011082P07LogH5 := by
  have hBridge1 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt2 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge6 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge8 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10033907960916278676241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 998684895553469315713809 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH6)) = q11EdgeS002G011082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 5 0 q11EdgeS002G011082P07LogH6 q11EdgeS002G011082P07LogH5 q11EdgeS002G011082P07LogH6_exact hBridge32
theorem q11EdgeS002G011082P07LogH4_exact : hsum (q11EdgeS002G011082P07LogY ^ 2) 4 2 = q11EdgeS002G011082P07LogH4 := by
  have hBridge1 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt2 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge6 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge8 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogH4 = N3.frac (410216260101348480775484) (3661844617029387490950633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10985533851088162472851899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10033907960916278676241 : Int) * (1 : Int) * (10985533851088162472851899 : Int) = (10033907960916278676241 : Int) * 998684895553469315713809 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH5) = N3.frac (10033907960916278676241) (10985533851088162472851899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10985533851088162472851899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3661844617029387490950633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10985533851088162472851899 + (10033907960916278676241 : Int) * 9) * (3661844617029387490950633 : Int) = (410216260101348480775484 : Int) * 9 * 10985533851088162472851899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH5)) = N3.frac (410216260101348480775484) (3661844617029387490950633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3661844617029387490950633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3661844617029387490950633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (410216260101348480775484 : Int) * 3661844617029387490950633 = (410216260101348480775484 : Int) * 3661844617029387490950633 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH5)) = q11EdgeS002G011082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 4 1 q11EdgeS002G011082P07LogH5 q11EdgeS002G011082P07LogH4 q11EdgeS002G011082P07LogH5_exact hBridge32
theorem q11EdgeS002G011082P07LogH3_exact : hsum (q11EdgeS002G011082P07LogY ^ 2) 3 3 = q11EdgeS002G011082P07LogH3 := by
  have hBridge1 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt2 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge6 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge8 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogH3 = N3.frac (526548773468075036590036153426871008467271131515) (3657028908891027692751896441511680600854375391097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P07LogH4 = N3.frac (410216260101348480775484) (3661844617029387490950633) := rfl
  have hInt19 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3661844617029387490950633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3657028908891027692751896441511680600854375391097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10033907960916278676241 : Int) * (410216260101348480775484 : Int) * (3657028908891027692751896441511680600854375391097 : Int) = (4116072197928223339765233210916636916646075644 : Int) * 998684895553469315713809 * 3661844617029387490950633 := rfl
  have hBridge23 : ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH4) = N3.frac (4116072197928223339765233210916636916646075644) (3657028908891027692751896441511680600854375391097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3657028908891027692751896441511680600854375391097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3657028908891027692751896441511680600854375391097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3657028908891027692751896441511680600854375391097 + (4116072197928223339765233210916636916646075644 : Int) * 7) * (3657028908891027692751896441511680600854375391097 : Int) = (526548773468075036590036153426871008467271131515 : Int) * 7 * 3657028908891027692751896441511680600854375391097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH4)) = N3.frac (526548773468075036590036153426871008467271131515) (3657028908891027692751896441511680600854375391097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3657028908891027692751896441511680600854375391097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3657028908891027692751896441511680600854375391097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (526548773468075036590036153426871008467271131515 : Int) * 3657028908891027692751896441511680600854375391097 = (526548773468075036590036153426871008467271131515 : Int) * 3657028908891027692751896441511680600854375391097 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH4)) = q11EdgeS002G011082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 3 2 q11EdgeS002G011082P07LogH4 q11EdgeS002G011082P07LogH3 q11EdgeS002G011082P07LogH4_exact hBridge32
theorem q11EdgeS002G011082P07LogH2_exact : hsum (q11EdgeS002G011082P07LogY ^ 2) 2 4 = q11EdgeS002G011082P07LogH2 := by
  have hBridge1 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt2 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge6 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge8 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogH2 = N3.frac (3678636243561413947170793138890778748182861092168080246564365524182734048) (18261097669559269227637773069609922784538673357104810801467872660492792365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P07LogH3 = N3.frac (526548773468075036590036153426871008467271131515) (3657028908891027692751896441511680600854375391097) := rfl
  have hInt19 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3657028908891027692751896441511680600854375391097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3652219533911853845527554613921984556907734671420962160293574532098558473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10033907960916278676241 : Int) * (526548773468075036590036153426871008467271131515 : Int) * (3652219533911853845527554613921984556907734671420962160293574532098558473 : Int) = (5283341929912020328647704993758838255025284149423617254158198416835115 : Int) * 998684895553469315713809 * 3657028908891027692751896441511680600854375391097 := rfl
  have hBridge23 : ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH3) = N3.frac (5283341929912020328647704993758838255025284149423617254158198416835115) (3652219533911853845527554613921984556907734671420962160293574532098558473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3652219533911853845527554613921984556907734671420962160293574532098558473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18261097669559269227637773069609922784538673357104810801467872660492792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3652219533911853845527554613921984556907734671420962160293574532098558473 + (5283341929912020328647704993758838255025284149423617254158198416835115 : Int) * 5) * (18261097669559269227637773069609922784538673357104810801467872660492792365 : Int) = (3678636243561413947170793138890778748182861092168080246564365524182734048 : Int) * 5 * 3652219533911853845527554613921984556907734671420962160293574532098558473 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH3)) = N3.frac (3678636243561413947170793138890778748182861092168080246564365524182734048) (18261097669559269227637773069609922784538673357104810801467872660492792365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18261097669559269227637773069609922784538673357104810801467872660492792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18261097669559269227637773069609922784538673357104810801467872660492792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3678636243561413947170793138890778748182861092168080246564365524182734048 : Int) * 18261097669559269227637773069609922784538673357104810801467872660492792365 = (3678636243561413947170793138890778748182861092168080246564365524182734048 : Int) * 18261097669559269227637773069609922784538673357104810801467872660492792365 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH3)) = q11EdgeS002G011082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 2 3 q11EdgeS002G011082P07LogH3 q11EdgeS002G011082P07LogH2 q11EdgeS002G011082P07LogH3_exact hBridge32
theorem q11EdgeS002G011082P07LogH1_exact : hsum (q11EdgeS002G011082P07LogY ^ 2) 1 5 = q11EdgeS002G011082P07LogH1 := by
  have hBridge1 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt2 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge6 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge8 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogH1 = N3.frac (6115938570428086264845715142583030514199250087750151863134031422503865418920150683576049466109663) (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P07LogH2 = N3.frac (3678636243561413947170793138890778748182861092168080246564365524182734048) (18261097669559269227637773069609922784538673357104810801467872660492792365) := rfl
  have hInt19 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18261097669559269227637773069609922784538673357104810801467872660492792365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10033907960916278676241 : Int) * (3678636243561413947170793138890778748182861092168080246564365524182734048 : Int) * (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 : Int) = (36911097489586026100994657986729459496431733454746201089656701946442965389490435706889599353568 : Int) * 998684895553469315713809 * 18261097669559269227637773069609922784538673357104810801467872660492792365 := rfl
  have hBridge23 : ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH2) = N3.frac (36911097489586026100994657986729459496431733454746201089656701946442965389490435706889599353568) (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 + (36911097489586026100994657986729459496431733454746201089656701946442965389490435706889599353568 : Int) * 3) * (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 : Int) = (6115938570428086264845715142583030514199250087750151863134031422503865418920150683576049466109663 : Int) * 3 * 18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH2)) = N3.frac (6115938570428086264845715142583030514199250087750151863134031422503865418920150683576049466109663) (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6115938570428086264845715142583030514199250087750151863134031422503865418920150683576049466109663 : Int) * 18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 = (6115938570428086264845715142583030514199250087750151863134031422503865418920150683576049466109663 : Int) * 18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH2)) = q11EdgeS002G011082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 1 4 q11EdgeS002G011082P07LogH2 q11EdgeS002G011082P07LogH1 q11EdgeS002G011082P07LogH2_exact hBridge32
theorem q11EdgeS002G011082P07LogH0_exact : hsum (q11EdgeS002G011082P07LogY ^ 2) 0 6 = q11EdgeS002G011082P07LogH0 := by
  have hBridge1 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt2 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge6 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge8 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P07LogH0 = N3.frac (18274465515345063183600575394151118769637452851349269941471812198338094571129168896586565691450376534579224697968457864348) (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P07LogH1 = N3.frac (6115938570428086264845715142583030514199250087750151863134031422503865418920150683576049466109663) (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285) := rfl
  have hInt19 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10033907960916278676241 : Int) * (6115938570428086264845715142583030514199250087750151863134031422503865418920150683576049466109663 : Int) * (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 : Int) = (61366764710293299477685210172496190842293696250487545695228000676250828479041174532086936587378811673476776805778616783 : Int) * 998684895553469315713809 * 18237082418815500716234161453788903164108455062886216986133124161672267360591980743607479600268285 := rfl
  have hBridge23 : ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH1) = N3.frac (61366764710293299477685210172496190842293696250487545695228000676250828479041174532086936587378811673476776805778616783) (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 + (61366764710293299477685210172496190842293696250487545695228000676250828479041174532086936587378811673476776805778616783 : Int) * 1) * (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 : Int) = (18274465515345063183600575394151118769637452851349269941471812198338094571129168896586565691450376534579224697968457864348 : Int) * 1 * 18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH1)) = N3.frac (18274465515345063183600575394151118769637452851349269941471812198338094571129168896586565691450376534579224697968457864348) (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18274465515345063183600575394151118769637452851349269941471812198338094571129168896586565691450376534579224697968457864348 : Int) * 18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 = (18274465515345063183600575394151118769637452851349269941471812198338094571129168896586565691450376534579224697968457864348 : Int) * 18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P07LogY ^ 2) * q11EdgeS002G011082P07LogH1)) = q11EdgeS002G011082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 0 5 q11EdgeS002G011082P07LogH1 q11EdgeS002G011082P07LogH0 q11EdgeS002G011082P07LogH1_exact hBridge32
theorem q11EdgeS002G011082P07LogP0_exact : (q11EdgeS002G011082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P07LogP0 := by
  have hBridge1 : q11EdgeS002G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P07LogP1_exact : (q11EdgeS002G011082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P07LogP1 := by
  have hBridge1 : q11EdgeS002G011082P07LogP1 = N3.frac (10033907960916278676241) (998684895553469315713809) := rfl
  have hBridge2 : q11EdgeS002G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt4 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge8 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge10 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10033907960916278676241 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 1 * 998684895553469315713809 := rfl
  have hBridge15 : (q11EdgeS002G011082P07LogP0 * (q11EdgeS002G011082P07LogY ^ 2)) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10033907960916278676241 : Int) * 998684895553469315713809 = (10033907960916278676241 : Int) * 998684895553469315713809 := rfl
  have hBridge19 : (q11EdgeS002G011082P07LogP0 * (q11EdgeS002G011082P07LogY ^ 2)) = q11EdgeS002G011082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 0 q11EdgeS002G011082P07LogP0 q11EdgeS002G011082P07LogP1 q11EdgeS002G011082P07LogP0_exact hBridge19
theorem q11EdgeS002G011082P07LogP2_exact : (q11EdgeS002G011082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P07LogP2 := by
  have hBridge1 : q11EdgeS002G011082P07LogP2 = N3.frac (100679308968139073407065232169253959297890081) (997371520606643916205062665866821982051193288481) := rfl
  have hBridge2 : q11EdgeS002G011082P07LogP1 = N3.frac (10033907960916278676241) (998684895553469315713809) := rfl
  have hBridge3 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt4 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge8 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge10 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge9.trans hBridge8
  have hInt11 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997371520606643916205062665866821982051193288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10033907960916278676241 : Int) * (10033907960916278676241 : Int) * (997371520606643916205062665866821982051193288481 : Int) = (100679308968139073407065232169253959297890081 : Int) * 998684895553469315713809 * 998684895553469315713809 := rfl
  have hBridge15 : (q11EdgeS002G011082P07LogP1 * (q11EdgeS002G011082P07LogY ^ 2)) = N3.frac (100679308968139073407065232169253959297890081) (997371520606643916205062665866821982051193288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997371520606643916205062665866821982051193288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997371520606643916205062665866821982051193288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100679308968139073407065232169253959297890081 : Int) * 997371520606643916205062665866821982051193288481 = (100679308968139073407065232169253959297890081 : Int) * 997371520606643916205062665866821982051193288481 := rfl
  have hBridge19 : (q11EdgeS002G011082P07LogP1 * (q11EdgeS002G011082P07LogY ^ 2)) = q11EdgeS002G011082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 1 q11EdgeS002G011082P07LogP1 q11EdgeS002G011082P07LogP2 q11EdgeS002G011082P07LogP1_exact hBridge19
theorem q11EdgeS002G011082P07LogP3_exact : (q11EdgeS002G011082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P07LogP3 := by
  have hBridge1 : q11EdgeS002G011082P07LogP3 = N3.frac (1010206919754960338992361263128939426129394641636963577203004265521) (996059872885051048780242167433268515520291274023898770989156690572334129) := rfl
  have hBridge2 : q11EdgeS002G011082P07LogP2 = N3.frac (100679308968139073407065232169253959297890081) (997371520606643916205062665866821982051193288481) := rfl
  have hBridge3 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt4 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge8 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge10 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge9.trans hBridge8
  have hInt11 : (997371520606643916205062665866821982051193288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996059872885051048780242167433268515520291274023898770989156690572334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100679308968139073407065232169253959297890081 : Int) * (10033907960916278676241 : Int) * (996059872885051048780242167433268515520291274023898770989156690572334129 : Int) = (1010206919754960338992361263128939426129394641636963577203004265521 : Int) * 997371520606643916205062665866821982051193288481 * 998684895553469315713809 := rfl
  have hBridge15 : (q11EdgeS002G011082P07LogP2 * (q11EdgeS002G011082P07LogY ^ 2)) = N3.frac (1010206919754960338992361263128939426129394641636963577203004265521) (996059872885051048780242167433268515520291274023898770989156690572334129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996059872885051048780242167433268515520291274023898770989156690572334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996059872885051048780242167433268515520291274023898770989156690572334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010206919754960338992361263128939426129394641636963577203004265521 : Int) * 996059872885051048780242167433268515520291274023898770989156690572334129 = (1010206919754960338992361263128939426129394641636963577203004265521 : Int) * 996059872885051048780242167433268515520291274023898770989156690572334129 := rfl
  have hBridge19 : (q11EdgeS002G011082P07LogP2 * (q11EdgeS002G011082P07LogY ^ 2)) = q11EdgeS002G011082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 2 q11EdgeS002G011082P07LogP2 q11EdgeS002G011082P07LogP3 q11EdgeS002G011082P07LogP2_exact hBridge19
theorem q11EdgeS002G011082P07LogP4_exact : (q11EdgeS002G011082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P07LogP4 := by
  have hBridge1 : q11EdgeS002G011082P07LogP4 = N3.frac (10136323254302008854062325228810497208188196183774592196145094603539416200899858358186561) (994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361) := rfl
  have hBridge2 : q11EdgeS002G011082P07LogP3 = N3.frac (1010206919754960338992361263128939426129394641636963577203004265521) (996059872885051048780242167433268515520291274023898770989156690572334129) := rfl
  have hBridge3 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt4 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge8 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge10 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge9.trans hBridge8
  have hInt11 : (996059872885051048780242167433268515520291274023898770989156690572334129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1010206919754960338992361263128939426129394641636963577203004265521 : Int) * (10033907960916278676241 : Int) * (994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361 : Int) = (10136323254302008854062325228810497208188196183774592196145094603539416200899858358186561 : Int) * 996059872885051048780242167433268515520291274023898770989156690572334129 * 998684895553469315713809 := rfl
  have hBridge15 : (q11EdgeS002G011082P07LogP3 * (q11EdgeS002G011082P07LogY ^ 2)) = N3.frac (10136323254302008854062325228810497208188196183774592196145094603539416200899858358186561) (994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10136323254302008854062325228810497208188196183774592196145094603539416200899858358186561 : Int) * 994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361 = (10136323254302008854062325228810497208188196183774592196145094603539416200899858358186561 : Int) * 994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361 := rfl
  have hBridge19 : (q11EdgeS002G011082P07LogP3 * (q11EdgeS002G011082P07LogY ^ 2)) = q11EdgeS002G011082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 3 q11EdgeS002G011082P07LogP3 q11EdgeS002G011082P07LogP4 q11EdgeS002G011082P07LogP3_exact hBridge19
theorem q11EdgeS002G011082P07LogP5_exact : (q11EdgeS002G011082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P07LogP5 := by
  have hBridge1 : q11EdgeS002G011082P07LogP5 = N3.frac (101706934595761727738169153330697757984762218683381210067924737357620628698458856932907137112369141738396197201) (993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049) := rfl
  have hBridge2 : q11EdgeS002G011082P07LogP4 = N3.frac (10136323254302008854062325228810497208188196183774592196145094603539416200899858358186561) (994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361) := rfl
  have hBridge3 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt4 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge8 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge10 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge9.trans hBridge8
  have hInt11 : (994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10136323254302008854062325228810497208188196183774592196145094603539416200899858358186561 : Int) * (10033907960916278676241 : Int) * (993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049 : Int) = (101706934595761727738169153330697757984762218683381210067924737357620628698458856932907137112369141738396197201 : Int) * 994749950117209129976408806570303808951370276157430017425443136091214583305017131469498887287361 * 998684895553469315713809 := rfl
  have hBridge15 : (q11EdgeS002G011082P07LogP4 * (q11EdgeS002G011082P07LogY ^ 2)) = N3.frac (101706934595761727738169153330697757984762218683381210067924737357620628698458856932907137112369141738396197201) (993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101706934595761727738169153330697757984762218683381210067924737357620628698458856932907137112369141738396197201 : Int) * 993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049 = (101706934595761727738169153330697757984762218683381210067924737357620628698458856932907137112369141738396197201 : Int) * 993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049 := rfl
  have hBridge19 : (q11EdgeS002G011082P07LogP4 * (q11EdgeS002G011082P07LogY ^ 2)) = q11EdgeS002G011082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 4 q11EdgeS002G011082P07LogP4 q11EdgeS002G011082P07LogP5 q11EdgeS002G011082P07LogP4_exact hBridge19
theorem q11EdgeS002G011082P07LogP6_exact : (q11EdgeS002G011082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P07LogP6 := by
  have hBridge1 : q11EdgeS002G011082P07LogP6 = N3.frac (1020518020720804877611302785772329429060250682549583956999340855920549812997728994188896165199898302692364521188238589053720669401441) (992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641) := rfl
  have hBridge2 : q11EdgeS002G011082P07LogP5 = N3.frac (101706934595761727738169153330697757984762218683381210067924737357620628698458856932907137112369141738396197201) (993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049) := rfl
  have hBridge3 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hInt4 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge8 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge10 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge9.trans hBridge8
  have hInt11 : (993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101706934595761727738169153330697757984762218683381210067924737357620628698458856932907137112369141738396197201 : Int) * (10033907960916278676241 : Int) * (992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641 : Int) = (1020518020720804877611302785772329429060250682549583956999340855920549812997728994188896165199898302692364521188238589053720669401441 : Int) * 993441750034623811861248555489743049752463226641751767042359138054282385962734239384789750265254421249404432063418868049 * 998684895553469315713809 := rfl
  have hBridge15 : (q11EdgeS002G011082P07LogP5 * (q11EdgeS002G011082P07LogY ^ 2)) = N3.frac (1020518020720804877611302785772329429060250682549583956999340855920549812997728994188896165199898302692364521188238589053720669401441) (992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1020518020720804877611302785772329429060250682549583956999340855920549812997728994188896165199898302692364521188238589053720669401441 : Int) * 992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641 = (1020518020720804877611302785772329429060250682549583956999340855920549812997728994188896165199898302692364521188238589053720669401441 : Int) * 992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641 := rfl
  have hBridge19 : (q11EdgeS002G011082P07LogP5 * (q11EdgeS002G011082P07LogY ^ 2)) = q11EdgeS002G011082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07LogY ^ 2) 5 q11EdgeS002G011082P07LogP5 q11EdgeS002G011082P07LogP6 q11EdgeS002G011082P07LogP5_exact hBridge19
def q11EdgeS002G011082P07LogPositive : QI := ⟨((540960890455 : Rat) / 1099511627776), ((270480445229 : Rat) / 549755813888)⟩
theorem q11EdgeS002G011082P07LogPositive_exact : logPos q11EdgeS002G011082P07LogArgument q11EdgeS002G011082P07LogK = q11EdgeS002G011082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P07LogArgument q11EdgeS002G011082P07LogK q11EdgeS002G011082P07LogDown q11EdgeS002G011082P07LogUp q11EdgeS002G011082P07LogY q11EdgeS002G011082P07LogH0 q11EdgeS002G011082P07LogP6 q11EdgeS002G011082P07LogPositive
    q11EdgeS002G011082P07LogDown_exact q11EdgeS002G011082P07LogUp_exact q11EdgeS002G011082P07LogY_exact q11EdgeS002G011082P07LogH0_exact q11EdgeS002G011082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P07LogDown = N3.frac (449586417559) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G011082P07LogUp = N3.frac (899172835119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082P07LogY = N3.frac (-100169396329) (999342231447) := rfl
  have hBridge7 : q11EdgeS002G011082P07LogH0 = N3.frac (18274465515345063183600575394151118769637452851349269941471812198338094571129168896586565691450376534579224697968457864348) (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565) := rfl
  have hBridge8 : q11EdgeS002G011082P07LogP6 = N3.frac (1020518020720804877611302785772329429060250682549583956999340855920549812997728994188896165199898302692364521188238589053720669401441) (992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (449586417559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449586417558 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999342231447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999342231446 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100169396329 : Int) * 1 < (0 : Int) * 999342231447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100169396328 rfl
  have hBridge16 : q11EdgeS002G011082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082P07LogY) = N3.frac (100169396329) (999342231447) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100169396329) (999342231447))
  have hInt18 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100169396329 : Int) * (18274465515345063183600575394151118769637452851349269941471812198338094571129168896586565691450376534579224697968457864348 : Int) * (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 : Int) = (-1830542178907242865231632529889168804554564866308856143172096589677185350234121000254559314003886693928547932020347776954811731178492 : Int) * 999342231447 * 18213098750634769884122890183978622578795159155098782395776584197661843742650127722054478754862997722905747921162679247565 := rfl
  have hBridge22 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0) = N3.frac (-1830542178907242865231632529889168804554564866308856143172096589677185350234121000254559314003886693928547932020347776954811731178492) (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1830542178907242865231632529889168804554564866308856143172096589677185350234121000254559314003886693928547932020347776954811731178492 : Int) * (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 : Int) = (-3661084357814485730463265059778337609109129732617712286344193179354370700468242000509118628007773387857095864040695553909623462356984 : Int) * 1 * 18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) = N3.frac (-3661084357814485730463265059778337609109129732617712286344193179354370700468242000509118628007773387857095864040695553909623462356984) (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (991482674990611341337439556047972027201752837575122670632179200546408412355682012157962788522474317889991541493202032452652006204935511408887579998328393527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100169396329 : Int) * (1020518020720804877611302785772329429060250682549583956999340855920549812997728994188896165199898302692364521188238589053720669401441 : Int) * (991482674990611341337439556047972027201752837575122670632179200546408412355682012157962788522474317889991541493202032452652006204935511408887579998328393527 : Int) = (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089 : Int) * 999342231447 * 992135270371784053506342897792174612791532058908163804297619020590927784129176156723653006981750803013096053724510413928255025558912375218188641 := rfl
  have hBridge32 : ((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) = N3.frac (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089) (991482674990611341337439556047972027201752837575122670632179200546408412355682012157962788522474317889991541493202032452652006204935511408887579998328393527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999342231447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100169396329 : Int) * (-100169396329 : Int) * (998684895553469315713809 : Int) = (10033907960916278676241 : Int) * 999342231447 * 999342231447 := rfl
  have hBridge37 : (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) = N3.frac (10033907960916278676241) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082P07LogY ^ 2) = (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogY) := pow_two q11EdgeS002G011082P07LogY
  have hBridge39 : (q11EdgeS002G011082P07LogY ^ 2) = N3.frac (10033907960916278676241) (998684895553469315713809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 998684895553469315713809 - (10033907960916278676241 : Int) * 1) * (998684895553469315713809 : Int) = (988650987592553037037568 : Int) * 1 * 998684895553469315713809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2)) = N3.frac (988650987592553037037568) (998684895553469315713809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (991482674990611341337439556047972027201752837575122670632179200546408412355682012157962788522474317889991541493202032452652006204935511408887579998328393527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (998684895553469315713809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (981521128610974296523740628316589832104708974276371956122431960737939324506688249109128553594568153306813330278730029735054151406713405933385880274315771904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (988650987592553037037568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089 : Int) * 998684895553469315713809 * (981521128610974296523740628316589832104708974276371956122431960737939324506688249109128553594568153306813330278730029735054151406713405933385880274315771904 : Int) = (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089 : Int) * 991482674990611341337439556047972027201752837575122670632179200546408412355682012157962788522474317889991541493202032452652006204935511408887579998328393527 * (988650987592553037037568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))) = N3.frac (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089) (981521128610974296523740628316589832104708974276371956122431960737939324506688249109128553594568153306813330278730029735054151406713405933385880274315771904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (981521128610974296523740628316589832104708974276371956122431960737939324506688249109128553594568153306813330278730029735054151406713405933385880274315771904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089 : Int) * (490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952 : Int) = (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089 : Int) * 1 * 981521128610974296523740628316589832104708974276371956122431960737939324506688249109128553594568153306813330278730029735054151406713405933385880274315771904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2)))) = N3.frac (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089) (490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G011082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G011082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G011082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((899172835119 : Int) * 549755813888 - (449586417559 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G011082P07LogUp - q11EdgeS002G011082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899172835118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (449586417559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (899172835118 : Int) = (1 : Int) * 1099511627776 * (449586417559 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082P07LogUp - q11EdgeS002G011082P07LogDown) / q11EdgeS002G011082P07LogDown) = N3.frac (1) (899172835118) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3661084357814485730463265059778337609109129732617712286344193179354370700468242000509118628007773387857095864040695553909623462356984 : Int) * 490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952 - (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089 : Int) * 18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555) * (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) = (-5429301999025031060164761973481292570757661373269110190282494666498771178772824004879137227327464876689947913088031584439271710917340916862149439361651817263 : Int) * 18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 * 490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) = N3.frac (-5429301999025031060164761973481292570757661373269110190282494666498771178772824004879137227327464876689947913088031584439271710917340916862149439361651817263) (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5429301999025031060164761973481292570757661373269110190282494666498771178772824004879137227327464876689947913088031584439271710917340916862149439361651817263 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360) * (2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 : Int) = (1266480406025367476023316769276689921411602159125789194693789896983223518825110077137789611323634196255169146069921909038345881621440398288437453632217263864196876770075137 : Int) * 26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) + ((q11EdgeS002G011082P07LogK : Rat) * L2.lo)) = N3.frac (1266480406025367476023316769276689921411602159125789194693789896983223518825110077137789611323634196255169146069921909038345881621440398288437453632217263864196876770075137) (2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3661084357814485730463265059778337609109129732617712286344193179354370700468242000509118628007773387857095864040695553909623462356984 : Int) * 490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952 + (102224674078468938041322927558050248941086540640402039582727067788467640353756351195842077862936870592885869485042989240333906805332126732710089 : Int) * 18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555) * (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) = (-5429301999013786346016130390296747048726275845885590670812050442144671201316092564440224028695922248125024857322814138795916982100904187113562905421053707473 : Int) * 18201118747023918743704722692828129056438571934777928367108052360562865045708212643157477794185242247180309912397193313958726041176555 * 490760564305487148261870314158294916052354487138185978061215980368969662253344124554564276797284076653406665139365014867527075703356702966692940137157885952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) = N3.frac (-5429301999013786346016130390296747048726275845885590670812050442144671201316092564440224028695922248125024857322814138795916982100904187113562905421053707473) (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899172835118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5429301999013786346016130390296747048726275845885590670812050442144671201316092564440224028695922248125024857322814138795916982100904187113562905421053707473 : Int) * 899172835118 + (1 : Int) * 26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360) * (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) = (-5429301998983767833464803582616501343825240632555822605010009617558677050793133291919246754406907815368338072906502978748983003126577433075542993835666719953 : Int) * 26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 * 899172835118 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) + ((q11EdgeS002G011082P07LogUp - q11EdgeS002G011082P07LogDown) / q11EdgeS002G011082P07LogDown)) = N3.frac (-5429301998983767833464803582616501343825240632555822605010009617558677050793133291919246754406907815368338072906502978748983003126577433075542993835666719953) (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5429301998983767833464803582616501343825240632555822605010009617558677050793133291919246754406907815368338072906502978748983003126577433075542993835666719953 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360) * (2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 : Int) = (1266480406029302643977470805026277268450521952063258086376926316826200504448761351998189220350017690457984285402252539331832102398325293575409540985892125388127246310055423 : Int) * 26991831036801793154402867278706220382879496792600228793366878920293331423933926850501035223850624215937366582665075817713989163684618663168111707543683727360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) + ((q11EdgeS002G011082P07LogUp - q11EdgeS002G011082P07LogDown) / q11EdgeS002G011082P07LogDown)) + ((q11EdgeS002G011082P07LogK : Rat) * L2.hi)) = N3.frac (1266480406029302643977470805026277268450521952063258086376926316826200504448761351998189220350017690457984285402252539331832102398325293575409540985892125388127246310055423) (2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540960890455 : Int) * 2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 ≤ (1266480406025367476023316769276689921411602159125789194693789896983223518825110077137789611323634196255169146069921909038345881621440398288437453632217263864196876770075137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847026018698598982805880922468937166716578315945951538753331534067078988233727780970321914860864717811583570490492360648234237323832750116220678873131784400595168696205312 rfl
  have hInt115 : (1266480406025367476023316769276689921411602159125789194693789896983223518825110077137789611323634196255169146069921909038345881621440398288437453632217263864196876770075137 : Int) * 1099511627776 < ((540960890455 : Int)+1) * 2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727115582558896244474055608474572925339648108519249724041819119800006604411338179961554765880504931688058475738400520527187397701632133990235286888404215599404831303794687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) + ((q11EdgeS002G011082P07LogK : Rat) * L2.lo))) = N3.frac (540960890455) 1099511627776 := root129_rdn_cert (540960890455 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540960890458 : Int)-1) * 2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 < (1266480406029302643977470805026277268450521952063258086376926316826200504448761351998189220350017690457984285402252539331832102398325293575409540985892125388127246310055423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025505739027464116314488123638032139985415142903502403783602011099471549279157141539466794734058747719392615847797814516613498838893394418819956978132374585527739506229247 rfl
  have hInt119 : (1266480406029302643977470805026277268450521952063258086376926316826200504448761351998189220350017690457984285402252539331832102398325293575409540985892125388127246310055423 : Int) * 1099511627776 ≤ (540960890458 : Int) * 2574141601257495227279936530943510092056226424465201262795150653867085592645065960931876680741369649499642046228892881175421635025464884106455965761536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1548635862230031110965448407305477952070811281561698859011548642767614043365908819392409886007310901780249430381095066658808136186571489687636008783403625414472260493770752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) + ((q11EdgeS002G011082P07LogUp - q11EdgeS002G011082P07LogDown) / q11EdgeS002G011082P07LogDown)) + ((q11EdgeS002G011082P07LogK : Rat) * L2.hi))) = N3.frac (540960890458) 1099511627776 := root129_rup_cert (540960890458 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082P07LogPositive.lo = N3.frac (540960890455) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G011082P07LogPositive.hi = N3.frac (270480445229) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540960890455 : Int) * 1099511627776 = (540960890455 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) + ((q11EdgeS002G011082P07LogK : Rat) * L2.lo))) = q11EdgeS002G011082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540960890458 : Int) * 549755813888 = (270480445229 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082P07LogY * q11EdgeS002G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P07LogY) * q11EdgeS002G011082P07LogP6) / ((1 : Rat) - (q11EdgeS002G011082P07LogY ^ 2))))) + ((q11EdgeS002G011082P07LogUp - q11EdgeS002G011082P07LogDown) / q11EdgeS002G011082P07LogDown)) + ((q11EdgeS002G011082P07LogK : Rat) * L2.hi))) = q11EdgeS002G011082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082P07LogValue : QI := ⟨((540960890455 : Rat) / 1099511627776), ((270480445229 : Rat) / 549755813888)⟩
theorem q11EdgeS002G011082P07LogValue_exact : logI q11EdgeS002G011082P07LogArgument = q11EdgeS002G011082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P07LogArgument q11EdgeS002G011082P07LogK q11EdgeS002G011082P07LogPositive q11EdgeS002G011082P07LogValue q11EdgeS002G011082P07LogK_exact q11EdgeS002G011082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P07LogArgument = N3.frac (157526965208049824274170812484787761689) (96312256759660909731517242056531640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96312256759660909731517242056531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96312256759660909731517242056531640624 rfl
  have hInt7 : (0 : Int) * 96312256759660909731517242056531640625 < (157526965208049824274170812484787761689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157526965208049824274170812484787761688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P07LogPositive.lo = N3.frac (540960890455) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G011082P07LogPositive.hi = N3.frac (270480445229) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G011082P07LogValue.lo = N3.frac (540960890455) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G011082P07LogValue.hi = N3.frac (270480445229) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (540960890455 : Int) * 1099511627776 = (540960890455 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G011082P07LogPositive.lo = q11EdgeS002G011082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270480445229 : Int) * 549755813888 = (270480445229 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G011082P07LogPositive.hi = q11EdgeS002G011082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P07AtanMagnitude : Rat := ((12452136052654015867 : Rat) / 1572028286718750000)
def q11EdgeS002G011082P07AtanReduced : Rat := ((1572028286718750000 : Rat) / 12452136052654015867)
def q11EdgeS002G011082P07AtanRatio : Rat := ((-6164022905779015867 : Rat) / 51380572497334813468)
def q11EdgeS002G011082P07AtanDown : Rat := ((-131906176389 : Rat) / 1099511627776)
def q11EdgeS002G011082P07AtanUp : Rat := ((-32976544097 : Rat) / 274877906944)
def q11EdgeS002G011082P07AtanIndex : Nat := 1
theorem q11EdgeS002G011082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P07AtanArgument = q11EdgeS002G011082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P07AtanArgument = N3.frac (12452136052654015867) (1572028286718750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1572028286718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1572028286718749999 rfl
  have hInt5 : (0 : Int) * 1572028286718750000 ≤ (12452136052654015867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12452136052654015867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P07AtanMagnitude = N3.frac (12452136052654015867) (1572028286718750000) := rfl
  have hInt8 : (1572028286718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1572028286718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12452136052654015867 : Int) * 1572028286718750000 = (12452136052654015867 : Int) * 1572028286718750000 := rfl
  have hBridge11 : q11EdgeS002G011082P07AtanArgument = q11EdgeS002G011082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P07AtanMagnitude = q11EdgeS002G011082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P07AtanMagnitude = N3.frac (12452136052654015867) (1572028286718750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1572028286718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1572028286718749999 rfl
  have hInt5 : (1 : Int) * 1572028286718750000 < (12452136052654015867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10880107765935265866 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1572028286718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1572028286718750000 * (12452136052654015867 : Int) = (1572028286718750000 : Int) * 1 * (12452136052654015867 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P07AtanMagnitude) = N3.frac (1572028286718750000) (12452136052654015867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P07AtanReduced = N3.frac (1572028286718750000) (12452136052654015867) := rfl
  have hInt14 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1572028286718750000 : Int) * 12452136052654015867 = (1572028286718750000 : Int) * 12452136052654015867 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P07AtanMagnitude) = q11EdgeS002G011082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P07AtanIndex_exact : atIdx q11EdgeS002G011082P07AtanReduced = q11EdgeS002G011082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P07AtanReduced = N3.frac (1572028286718750000) (12452136052654015867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12452136052654015867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12452136052654015866 rfl
  have hInt12 : (1 : Int) * 12452136052654015867 ≤ (1572028286718750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124090241095984133 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G011082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12452136052654015867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12452136052654015866 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1572028286718750000 : Int) * 8 < (3 : Int) * 12452136052654015867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24780181864212047600 rfl
  have hBridge25 : q11EdgeS002G011082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G011082P07AtanIndex]
theorem q11EdgeS002G011082P07AtanRatio_exact : (q11EdgeS002G011082P07AtanReduced - (q11EdgeS002G011082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P07AtanReduced * ((q11EdgeS002G011082P07AtanIndex : Rat) / 4)) = q11EdgeS002G011082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P07AtanReduced = N3.frac (1572028286718750000) (12452136052654015867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G011082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G011082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G011082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49808544210616063468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1572028286718750000 : Int) * 4 - (1 : Int) * 12452136052654015867) * (49808544210616063468 : Int) = (-6164022905779015867 : Int) * 12452136052654015867 * 4 := rfl
  have hBridge16 : (q11EdgeS002G011082P07AtanReduced - ((q11EdgeS002G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6164022905779015867) (49808544210616063468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1572028286718750000 : Int) * (1 : Int) * (12452136052654015867 : Int) = (393007071679687500 : Int) * 12452136052654015867 * 4 := rfl
  have hBridge22 : (q11EdgeS002G011082P07AtanReduced * ((q11EdgeS002G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (393007071679687500) (12452136052654015867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12452136052654015867 + (393007071679687500 : Int) * 1) * (12452136052654015867 : Int) = (12845143124333703367 : Int) * 1 * 12452136052654015867 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P07AtanReduced * ((q11EdgeS002G011082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12845143124333703367) (12452136052654015867) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49808544210616063468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12452136052654015867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51380572497334813468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12845143124333703367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6164022905779015867 : Int) * 12452136052654015867 * (51380572497334813468 : Int) = (-6164022905779015867 : Int) * 49808544210616063468 * (12845143124333703367 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P07AtanReduced - ((q11EdgeS002G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P07AtanReduced * ((q11EdgeS002G011082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6164022905779015867) (51380572497334813468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P07AtanRatio = N3.frac (-6164022905779015867) (51380572497334813468) := rfl
  have hInt35 : (51380572497334813468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51380572497334813468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6164022905779015867 : Int) * 51380572497334813468 = (-6164022905779015867 : Int) * 51380572497334813468 := rfl
  have hBridge38 : ((q11EdgeS002G011082P07AtanReduced - ((q11EdgeS002G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P07AtanReduced * ((q11EdgeS002G011082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P07AtanDown_exact : rdn q11EdgeS002G011082P07AtanRatio = q11EdgeS002G011082P07AtanDown := by
  have hBridge1 : q11EdgeS002G011082P07AtanRatio = N3.frac (-6164022905779015867) (51380572497334813468) := rfl
  have hInt2 : 0 < (51380572497334813468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-131906176389 : Int) * 51380572497334813468 ≤ (-6164022905779015867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19612924431918885260 rfl
  have hInt4 : (-6164022905779015867 : Int) * 1099511627776 < ((-131906176389 : Int)+1) * 51380572497334813468 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31767648065415928207 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P07AtanRatio) = N3.frac (-131906176389) 1099511627776 := root129_rdn_cert (-131906176389 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131906176389 : Int) * 1099511627776 = (-131906176389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P07AtanRatio) = q11EdgeS002G011082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P07AtanUp_exact : rup q11EdgeS002G011082P07AtanRatio = q11EdgeS002G011082P07AtanUp := by
  have hBridge1 : q11EdgeS002G011082P07AtanRatio = N3.frac (-6164022905779015867) (51380572497334813468) := rfl
  have hInt2 : 0 < (51380572497334813468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-131906176388 : Int)-1) * 51380572497334813468 < (-6164022905779015867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19612924431918885259 rfl
  have hInt4 : (-6164022905779015867 : Int) * 1099511627776 ≤ (-131906176388 : Int) * 51380572497334813468 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31767648065415928208 rfl
  have hBridge5 : (rup q11EdgeS002G011082P07AtanRatio) = N3.frac (-131906176388) 1099511627776 := root129_rup_cert (-131906176388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P07AtanUp = N3.frac (-32976544097) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131906176388 : Int) * 274877906944 = (-32976544097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P07AtanRatio) = q11EdgeS002G011082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P07AtanH0 : Rat := ((989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G011082P07AtanH1 : Rat := ((815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G011082P07AtanH2 : Rat := ((134664099618786450968686678610093280198467983971881977958229922613743995077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G011082P07AtanH3 : Rat := ((15898676255566039043125791932477662912836648813335 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G011082P07AtanH4 : Rat := ((13141590861434827092054047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P07AtanP1 : Rat := ((17399239369565981079321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082P07AtanP2 : Rat := ((302733530639454798716182444559047364093821041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082P07AtanP3 : Rat := ((5267333164789711128936547897042814487597169937253144022892199793161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082P07AtanP4 : Rat := ((91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082P07AtanP5 : Rat := ((1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082P07AtanP6 : Rat := ((27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082P07AtanH6_exact : hsum (-q11EdgeS002G011082P07AtanDown ^ 2) 6 0 = q11EdgeS002G011082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge8 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (-17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P07AtanH5_exact : hsum (-q11EdgeS002G011082P07AtanDown ^ 2) 5 1 = q11EdgeS002G011082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge8 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (-17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17399239369565981079321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH6)) = q11EdgeS002G011082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P07AtanDown ^ 2) 5 0 q11EdgeS002G011082P07AtanH6 q11EdgeS002G011082P07AtanH5 q11EdgeS002G011082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45984e60741bef62 : q11EdgeS002G011082P07AtanH4 = N3.frac (13141590861434827092054047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanH4_exact : hsum (-q11EdgeS002G011082P07AtanDown ^ 2) 4 2 = q11EdgeS002G011082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge8 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (-17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P07AtanH4 = N3.frac (13141590861434827092054047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45984e60741bef62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17399239369565981079321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17399239369565981079321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH5) = N3.frac (-17399239369565981079321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17399239369565981079321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13141590861434827092054047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH5)) = N3.frac (13141590861434827092054047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13141590861434827092054047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13141590861434827092054047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH5)) = q11EdgeS002G011082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P07AtanDown ^ 2) 4 1 q11EdgeS002G011082P07AtanH5 q11EdgeS002G011082P07AtanH4 q11EdgeS002G011082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f896683c2c5bbb8 : q11EdgeS002G011082P07AtanH3 = N3.frac (15898676255566039043125791932477662912836648813335) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanH3_exact : hsum (-q11EdgeS002G011082P07AtanDown ^ 2) 3 3 = q11EdgeS002G011082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge8 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (-17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P07AtanH3 = N3.frac (15898676255566039043125791932477662912836648813335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f896683c2c5bbb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P07AtanH4 = N3.frac (13141590861434827092054047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45984e60741bef62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17399239369565981079321 : Int) * (13141590861434827092054047 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25405965010556151016391603914492900482658451343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH4) = N3.frac (-25405965010556151016391603914492900482658451343) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25405965010556151016391603914492900482658451343 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15898676255566039043125791932477662912836648813335 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH4)) = N3.frac (15898676255566039043125791932477662912836648813335) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15898676255566039043125791932477662912836648813335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15898676255566039043125791932477662912836648813335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH4)) = q11EdgeS002G011082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P07AtanDown ^ 2) 3 2 q11EdgeS002G011082P07AtanH4 q11EdgeS002G011082P07AtanH3 q11EdgeS002G011082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ce69048611b19ec : q11EdgeS002G011082P07AtanH2 = N3.frac (134664099618786450968686678610093280198467983971881977958229922613743995077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanH2_exact : hsum (-q11EdgeS002G011082P07AtanDown ^ 2) 2 4 = q11EdgeS002G011082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge8 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (-17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P07AtanH2 = N3.frac (134664099618786450968686678610093280198467983971881977958229922613743995077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ce69048611b19ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P07AtanH3 = N3.frac (15898676255566039043125791932477662912836648813335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f896683c2c5bbb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17399239369565981079321 : Int) * (15898676255566039043125791932477662912836648813335 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-276624873829828481845445789422289104049655217508136363426750977157545535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH3) = N3.frac (-276624873829828481845445789422289104049655217508136363426750977157545535) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-276624873829828481845445789422289104049655217508136363426750977157545535 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134664099618786450968686678610093280198467983971881977958229922613743995077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH3)) = N3.frac (134664099618786450968686678610093280198467983971881977958229922613743995077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134664099618786450968686678610093280198467983971881977958229922613743995077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134664099618786450968686678610093280198467983971881977958229922613743995077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH3)) = q11EdgeS002G011082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P07AtanDown ^ 2) 2 3 q11EdgeS002G011082P07AtanH3 q11EdgeS002G011082P07AtanH2 q11EdgeS002G011082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e11b1f45139c142 : q11EdgeS002G011082P07AtanH1 = N3.frac (815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanH1_exact : hsum (-q11EdgeS002G011082P07AtanDown ^ 2) 1 5 = q11EdgeS002G011082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge8 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (-17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P07AtanH1 = N3.frac (815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e11b1f45139c142
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P07AtanH2 = N3.frac (134664099618786450968686678610093280198467983971881977958229922613743995077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ce69048611b19ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17399239369565981079321 : Int) * (134664099618786450968686678610093280198467983971881977958229922613743995077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2343052903754344442146192864866053533925147519060848086571492997495305203086685718135462970502717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH2) = N3.frac (-2343052903754344442146192864866053533925147519060848086571492997495305203086685718135462970502717) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2343052903754344442146192864866053533925147519060848086571492997495305203086685718135462970502717 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH2)) = N3.frac (815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH2)) = q11EdgeS002G011082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P07AtanDown ^ 2) 1 4 q11EdgeS002G011082P07AtanH2 q11EdgeS002G011082P07AtanH1 q11EdgeS002G011082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34060e6d9845381d : q11EdgeS002G011082P07AtanH0 = N3.frac (989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanH0_exact : hsum (-q11EdgeS002G011082P07AtanDown ^ 2) 0 6 = q11EdgeS002G011082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge8 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (-17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P07AtanH0 = N3.frac (989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34060e6d9845381d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P07AtanH1 = N3.frac (815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e11b1f45139c142
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17399239369565981079321 : Int) * (815325850118287348395644778280679403520265798550128772169896540019068678816286554604434014559073609 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4728683210134319181236127254455153133048087512987732725439433091717639439360015100005501293642396893218060743378568913163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH1) = N3.frac (-4728683210134319181236127254455153133048087512987732725439433091717639439360015100005501293642396893218060743378568913163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4728683210134319181236127254455153133048087512987732725439433091717639439360015100005501293642396893218060743378568913163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH1)) = N3.frac (989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P07AtanDown ^ 2)) * q11EdgeS002G011082P07AtanH1)) = q11EdgeS002G011082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P07AtanDown ^ 2) 0 5 q11EdgeS002G011082P07AtanH1 q11EdgeS002G011082P07AtanH0 q11EdgeS002G011082P07AtanH1_exact hBridge33
theorem q11EdgeS002G011082P07AtanP0_exact : (q11EdgeS002G011082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c63f39437559636a : q11EdgeS002G011082P07AtanP1 = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanP1_exact : (q11EdgeS002G011082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P07AtanP1 = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c63f39437559636a
  have hBridge2 : q11EdgeS002G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge10 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17399239369565981079321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P07AtanP0 * (q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17399239369565981079321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17399239369565981079321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P07AtanP0 * (q11EdgeS002G011082P07AtanDown ^ 2)) = q11EdgeS002G011082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07AtanDown ^ 2) 0 q11EdgeS002G011082P07AtanP0 q11EdgeS002G011082P07AtanP1 q11EdgeS002G011082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c91161c6b4e90e0 : q11EdgeS002G011082P07AtanP2 = N3.frac (302733530639454798716182444559047364093821041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanP2_exact : (q11EdgeS002G011082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P07AtanP2 = N3.frac (302733530639454798716182444559047364093821041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c91161c6b4e90e0
  have hBridge2 : q11EdgeS002G011082P07AtanP1 = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c63f39437559636a
  have hBridge3 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge10 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17399239369565981079321 : Int) * (17399239369565981079321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (302733530639454798716182444559047364093821041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P07AtanP1 * (q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (302733530639454798716182444559047364093821041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302733530639454798716182444559047364093821041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (302733530639454798716182444559047364093821041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P07AtanP1 * (q11EdgeS002G011082P07AtanDown ^ 2)) = q11EdgeS002G011082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07AtanDown ^ 2) 1 q11EdgeS002G011082P07AtanP1 q11EdgeS002G011082P07AtanP2 q11EdgeS002G011082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_03125740e2e6e266 : q11EdgeS002G011082P07AtanP3 = N3.frac (5267333164789711128936547897042814487597169937253144022892199793161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanP3_exact : (q11EdgeS002G011082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P07AtanP3 = N3.frac (5267333164789711128936547897042814487597169937253144022892199793161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03125740e2e6e266
  have hBridge2 : q11EdgeS002G011082P07AtanP2 = N3.frac (302733530639454798716182444559047364093821041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c91161c6b4e90e0
  have hBridge3 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge10 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302733530639454798716182444559047364093821041 : Int) * (17399239369565981079321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5267333164789711128936547897042814487597169937253144022892199793161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P07AtanP2 * (q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (5267333164789711128936547897042814487597169937253144022892199793161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5267333164789711128936547897042814487597169937253144022892199793161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5267333164789711128936547897042814487597169937253144022892199793161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P07AtanP2 * (q11EdgeS002G011082P07AtanDown ^ 2)) = q11EdgeS002G011082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07AtanDown ^ 2) 2 q11EdgeS002G011082P07AtanP2 q11EdgeS002G011082P07AtanP3 q11EdgeS002G011082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0177ec785607efe7 : q11EdgeS002G011082P07AtanP4 = N3.frac (91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanP4_exact : (q11EdgeS002G011082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P07AtanP4 = N3.frac (91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0177ec785607efe7
  have hBridge2 : q11EdgeS002G011082P07AtanP3 = N3.frac (5267333164789711128936547897042814487597169937253144022892199793161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03125740e2e6e266
  have hBridge3 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge10 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5267333164789711128936547897042814487597169937253144022892199793161 : Int) * (17399239369565981079321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P07AtanP3 * (q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P07AtanP3 * (q11EdgeS002G011082P07AtanDown ^ 2)) = q11EdgeS002G011082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07AtanDown ^ 2) 3 q11EdgeS002G011082P07AtanP3 q11EdgeS002G011082P07AtanP4 q11EdgeS002G011082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0958fe678f9f1bdd : q11EdgeS002G011082P07AtanP5 = N3.frac (1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanP5_exact : (q11EdgeS002G011082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P07AtanP5 = N3.frac (1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0958fe678f9f1bdd
  have hBridge2 : q11EdgeS002G011082P07AtanP4 = N3.frac (91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0177ec785607efe7
  have hBridge3 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge10 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91647590573429717390481198731932809284856346313075985011084588184257715326374235734323681 : Int) * (17399239369565981079321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P07AtanP4 * (q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P07AtanP4 * (q11EdgeS002G011082P07AtanDown ^ 2)) = q11EdgeS002G011082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07AtanDown ^ 2) 4 q11EdgeS002G011082P07AtanP4 q11EdgeS002G011082P07AtanP5 q11EdgeS002G011082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1eac0abaf3f51a65 : q11EdgeS002G011082P07AtanP6 = N3.frac (27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanP6_exact : (q11EdgeS002G011082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P07AtanP6 = N3.frac (27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1eac0abaf3f51a65
  have hBridge2 : q11EdgeS002G011082P07AtanP5 = N3.frac (1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0958fe678f9f1bdd
  have hBridge3 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131906176389 : Int) * (-131906176389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17399239369565981079321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P07AtanDown ^ 2) = (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanDown) := pow_two q11EdgeS002G011082P07AtanDown
  have hBridge10 : (q11EdgeS002G011082P07AtanDown ^ 2) = N3.frac (17399239369565981079321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1594598366031082426404923275584358765241698504227464322920028173096747939918000271757574068762676292978349700601 : Int) * (17399239369565981079321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P07AtanP5 * (q11EdgeS002G011082P07AtanDown ^ 2)) = N3.frac (27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P07AtanP5 * (q11EdgeS002G011082P07AtanDown ^ 2)) = q11EdgeS002G011082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P07AtanDown ^ 2) 5 q11EdgeS002G011082P07AtanP5 q11EdgeS002G011082P07AtanP6 q11EdgeS002G011082P07AtanP5_exact hBridge19
def q11EdgeS002G011082P07AtanSeries : QI := ⟨((-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513 : Rat) / (385 * 2 ^ 520)), ((-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS002G011082P07AtanShifted : QI := ⟨((15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247 : Rat) / (36716461181640625 * 2 ^ 520)), ((15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS002G011082P07AtanPositive : QI := ⟨((182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031 : Rat) / (36716461181640625 * 2 ^ 520)), ((182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS002G011082P07AtanValue : QI := ⟨((198628838905 : Rat) / 137438953472), ((794515355621 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a865f79b924b0a25 : q11EdgeS002G011082P07AtanSeries.lo = N3.frac (-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbd1d2d1153e6ec3 : q11EdgeS002G011082P07AtanSeries.hi = N3.frac (-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanSeries_exact : atser q11EdgeS002G011082P07AtanRatio = q11EdgeS002G011082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P07AtanRatio q11EdgeS002G011082P07AtanDown q11EdgeS002G011082P07AtanUp q11EdgeS002G011082P07AtanH0 q11EdgeS002G011082P07AtanP6 q11EdgeS002G011082P07AtanSeries
    q11EdgeS002G011082P07AtanDown_exact q11EdgeS002G011082P07AtanUp_exact q11EdgeS002G011082P07AtanH0_exact q11EdgeS002G011082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P07AtanDown = N3.frac (-131906176389) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P07AtanUp = N3.frac (-32976544097) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G011082P07AtanH0 = N3.frac (989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34060e6d9845381d
  have hBridge7 : q11EdgeS002G011082P07AtanP6 = N3.frac (27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1eac0abaf3f51a65
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-131906176389 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131906176388 rfl
  have hBridge11 : q11EdgeS002G011082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-131906176389 : Int) * (989437519853325487836292753966704418483888642726263319714364419176431695037123844832407959719210668209604660466129216036597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-130512920019667441206763505960574692457561487262084291293103654172911933277177113779701470478329809312706667167401695330589651361308233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanH0) = N3.frac (-130512920019667441206763505960574692457561487262084291293103654172911933277177113779701470478329809312706667167401695330589651361308233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G011082P07AtanDown) = N3.frac (131906176389) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-131906176389) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (131906176389 : Int) * (27744798668893594135478361246702385534117019516120093557251014766711381425867942174106954615194393559686781374646707738000531182371921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3659710307096370835506584681500186810850321553660292489669934823767075163814395107838204104023449296407930183595828523446829264317645338826773269 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G011082P07AtanDown) * q11EdgeS002G011082P07AtanP6) = N3.frac (3659710307096370835506584681500186810850321553660292489669934823767075163814395107838204104023449296407930183595828523446829264317645338826773269) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3659710307096370835506584681500186810850321553660292489669934823767075163814395107838204104023449296407930183595828523446829264317645338826773269 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (281516177468951602731275744730783600834640119512330191513071909520544243370338085218323392617188407415994629507371424880525328024434256832828713 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G011082P07AtanDown) * q11EdgeS002G011082P07AtanP6) / (13 : Rat)) = N3.frac (281516177468951602731275744730783600834640119512330191513071909520544243370338085218323392617188407415994629507371424880525328024434256832828713) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-130512920019667441206763505960574692457561487262084291293103654172911933277177113779701470478329809312706667167401695330589651361308233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (281516177468951602731275744730783600834640119512330191513071909520544243370338085218323392617188407415994629507371424880525328024434256832828713 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanH0) - (((-q11EdgeS002G011082P07AtanDown) * q11EdgeS002G011082P07AtanP6) / (13 : Rat))) = N3.frac (-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-130512920019667441206763505960574692457561487262084291293103654172911933277177113779701470478329809312706667167401695330589651361308233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (281516177468951602731275744730783600834640119512330191513071909520544243370338085218323392617188407415994629507371424880525328024434256832828713 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-157780438804966622060376728367062892471728817420561824043554987353793121215696567564588945498775890236495818389207784663764199147162052190601752259032105692503 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanH0) + (((-q11EdgeS002G011082P07AtanDown) * q11EdgeS002G011082P07AtanP6) / (13 : Rat))) = N3.frac (-157780438804966622060376728367062892471728817420561824043554987353793121215696567564588945498775890236495818389207784663764199147162052190601752259032105692503) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-32976544097 : Int) * 1099511627776 - (-131906176389 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G011082P07AtanUp - q11EdgeS002G011082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-157780438804966622060376728367062892471728817420561824043554987353793121215696567564588945498775890236495818389207784663764199147162052190601752259032105692503 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanH0) + (((-q11EdgeS002G011082P07AtanDown) * q11EdgeS002G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P07AtanUp - q11EdgeS002G011082P07AtanDown)) = N3.frac (-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G011082P07AtanSeries.lo = N3.frac (-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a865f79b924b0a25
  have hBridge53 : q11EdgeS002G011082P07AtanSeries.hi = N3.frac (-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd1d2d1153e6ec3
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanH0) - (((-q11EdgeS002G011082P07AtanDown) * q11EdgeS002G011082P07AtanP6) / (13 : Rat))) = q11EdgeS002G011082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G011082P07AtanDown * q11EdgeS002G011082P07AtanH0) + (((-q11EdgeS002G011082P07AtanDown) * q11EdgeS002G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P07AtanUp - q11EdgeS002G011082P07AtanDown)) = q11EdgeS002G011082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_28d6e183e4236581 : q11EdgeS002G011082P07AtanShifted.lo = N3.frac (15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b746dc24b4c57d15 : q11EdgeS002G011082P07AtanShifted.hi = N3.frac (15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanShifted_exact : atanS q11EdgeS002G011082P07AtanReduced = q11EdgeS002G011082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P07AtanReduced q11EdgeS002G011082P07AtanRatio q11EdgeS002G011082P07AtanIndex q11EdgeS002G011082P07AtanSeries q11EdgeS002G011082P07AtanShifted
    q11EdgeS002G011082P07AtanIndex_exact q11EdgeS002G011082P07AtanRatio_exact q11EdgeS002G011082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G011082P07AtanSeries.lo = N3.frac (-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a865f79b924b0a25
  have hBridge9 : q11EdgeS002G011082P07AtanSeries.hi = N3.frac (-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd1d2d1153e6ec3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-157780438805183389517027821101165974795171520793204496935579481601258186586027386631984105824393999248811053462918100528484875144320056693180566636793383801513 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G011082P07AtanSeries.lo) = N3.frac (15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-157780438803764748868505071357980977538258448392848613758628973460712345786240799445143335735029572386816373980311251295282457597347304719965226269189183974743 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G011082P07AtanSeries.hi) = N3.frac (15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G011082P07AtanShifted.lo = N3.frac (15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28d6e183e4236581
  have hBridge21 : q11EdgeS002G011082P07AtanShifted.hi = N3.frac (15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b746dc24b4c57d15
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G011082P07AtanSeries.lo) = q11EdgeS002G011082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G011082P07AtanSeries.hi) = q11EdgeS002G011082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G011082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6ab689d76f49be87 : q11EdgeS002G011082P07AtanPositive.lo = N3.frac (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fa4679c241ee4d6 : q11EdgeS002G011082P07AtanPositive.hi = N3.frac (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P07AtanPositive_exact : atanP q11EdgeS002G011082P07AtanMagnitude = q11EdgeS002G011082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P07AtanMagnitude q11EdgeS002G011082P07AtanReduced q11EdgeS002G011082P07AtanShifted q11EdgeS002G011082P07AtanPositive
    q11EdgeS002G011082P07AtanReduced_exact q11EdgeS002G011082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P07AtanMagnitude = N3.frac (12452136052654015867) (1572028286718750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1572028286718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1572028286718749999 rfl
  have hInt7 : (1 : Int) * 1572028286718750000 < (12452136052654015867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10880107765935265866 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P07AtanShifted.lo = N3.frac (15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28d6e183e4236581
  have hBridge24 : q11EdgeS002G011082P07AtanShifted.hi = N3.frac (15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b746dc24b4c57d15
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (15826452706209704507040135328677837543090759352151612014978854824009265478124236555144712734204147163854153227427439922610036901604031746493023260678846162515042083942799449 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P07AtanShifted.hi) = N3.frac (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (15826452706074412391717478998346485118738008172647005809458297350721586436986211689171506765826793072013231353928379364589571372461797697310166478434727401963795345423886247 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P07AtanShifted.lo) = N3.frac (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P07AtanPositive.lo = N3.frac (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ab689d76f49be87
  have hBridge46 : q11EdgeS002G011082P07AtanPositive.hi = N3.frac (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fa4679c241ee4d6
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P07AtanShifted.hi) = q11EdgeS002G011082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P07AtanShifted.lo) = q11EdgeS002G011082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P07AtanValue_exact : atanI q11EdgeS002G011082P07AtanArgument = q11EdgeS002G011082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P07AtanArgument q11EdgeS002G011082P07AtanMagnitude q11EdgeS002G011082P07AtanPositive q11EdgeS002G011082P07AtanValue
    q11EdgeS002G011082P07AtanMagnitude_exact q11EdgeS002G011082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P07AtanArgument = N3.frac (12452136052654015867) (1572028286718750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1572028286718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1572028286718749999 rfl
  have hInt7 : (0 : Int) * 1572028286718750000 ≤ (12452136052654015867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12452136052654015867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P07AtanPositive.lo = N3.frac (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ab689d76f49be87
  have hBridge10 : q11EdgeS002G011082P07AtanPositive.hi = N3.frac (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fa4679c241ee4d6
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1589030711240 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 49677108205079666499342086032975486756527188068729806672930320250539673043893245497411254893521187273953815230592715789835928350880157840482572077777130694640659804828205056 rfl
  have hInt13 : (182134000101144970108113442687265739011861657860941777368677404378320795668753555347492944938444462677912315370844808747562862375829575906559145730591367035292521332571269031 : Int) * 1099511627776 < ((1589030711240 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76348430198921795496165717294887080603813530703928187722176397421161478117686724865594643661026122776355322108318346944018936026136429792070576234413845305359340195171794943 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P07AtanPositive.lo) = N3.frac (1589030711240) 1099511627776 := root129_rdn_cert (1589030711240 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1589030711242 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72406824437583102078342591205553202180841213883784113381816384923063467940300191249717467304052352463039500848650419562018206269052146499588138534054342567635189131995250687 rfl
  have hInt17 : (182134000101280262224066226709617098746191948057085696410999665445471764681867113801824656662629716621568266737116605855834873591666365269411276834720568734006533812651137113 : Int) * 1099511627776 ≤ (1589030711242 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53618713966418359917165212122309365179499504888873881013290332748637683221279779113288431250494957587269636490260643171836658107964441132965009778136633432364810868004749312 rfl
  have hBridge18 : (rup q11EdgeS002G011082P07AtanPositive.hi) = N3.frac (1589030711242) 1099511627776 := root129_rup_cert (1589030711242 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P07AtanValue.lo = N3.frac (198628838905) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G011082P07AtanValue.hi = N3.frac (794515355621) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1589030711240 : Int) * 137438953472 = (198628838905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P07AtanPositive.lo) = q11EdgeS002G011082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1589030711242 : Int) * 549755813888 = (794515355621 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P07AtanPositive.hi) = q11EdgeS002G011082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P07 : EV := ⟨⟨((-797361206393 : Rat) / 1099511627776), ((-398680603195 : Rat) / 549755813888)⟩, ⟨((540960890455 : Rat) / 2199023255552), ((270480445229 : Rat) / 1099511627776)⟩, ⟨((198628838905 : Rat) / 137438953472), ((794515355621 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G011082P07AtU_exact : edge q11EdgeS002G011082P07U q11EdgeS002G011082Y = q11EdgeS002G011082P07 := by
  refine q11Edge082_exact q11EdgeS002G011082P07U q11EdgeS002G011082Y q11EdgeS002G011082P07LogArgument q11EdgeS002G011082P07AtanArgument q11EdgeS002G011082P07LogValue q11EdgeS002G011082P07AtanValue q11EdgeS002G011082P07
    q11EdgeS002G011082P07LogArgument_exact q11EdgeS002G011082P07AtanArgument_exact q11EdgeS002G011082P07LogValue_exact q11EdgeS002G011082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P07U = N3.frac (12452136052654015867) (9813880820534805625) := rfl
  have hBridge5 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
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
  have hInt17 : 0 < (9813880820534805625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9813880820534805624 rfl
  have hInt18 : (0 : Int) * 9813880820534805625 ≤ (12452136052654015867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12452136052654015867 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P07LogValue.lo = N3.frac (540960890455) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G011082P07LogValue.hi = N3.frac (270480445229) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (540960890455 : Int) * (2199023255552 : Int) = (540960890455 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.lo) = N3.frac (540960890455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (270480445229 : Int) * (1099511627776 : Int) = (270480445229 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.hi) = N3.frac (270480445229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P07AtanValue.lo = N3.frac (198628838905) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G011082P07AtanValue.hi = N3.frac (794515355621) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((540960890455 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1658062365097 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1658062365097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9813880820534805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12452136052654015867 : Int) * (-1658062365097 : Int) * (21580952151571781319215022080000 : Int) = (-20646418153973139272292984994099 : Int) * 9813880820534805625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.lo) - (1 : Rat))) = N3.frac (-20646418153973139272292984994099) (21580952151571781319215022080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (198628838905 : Int) * (134880950947323633245093888 : Int) = (31225015331676174479296875 : Int) * 15702209312855689 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P07AtanValue.lo) = N3.frac (31225015331676174479296875) (134880950947323633245093888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20646418153973139272292984994099 : Int) * 134880950947323633245093888 + (31225015331676174479296875 : Int) * 21580952151571781319215022080000) * (21580952151571781319215022080000 : Int) = (-15650415700904951355605484994099 : Int) * 21580952151571781319215022080000 * 134880950947323633245093888 := rfl
  have hBridge57 : ((q11EdgeS002G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P07AtanValue.lo)) = N3.frac (-15650415700904951355605484994099) (21580952151571781319215022080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((270480445229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829031182547 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.hi) - (1 : Rat)) = N3.frac (-829031182547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9813880820534805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12452136052654015867 : Int) * (-829031182547 : Int) * (10790476075785890659607511040000 : Int) = (-10323209076967891432067511473249 : Int) * 9813880820534805625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.hi) - (1 : Rat))) = N3.frac (-10323209076967891432067511473249) (10790476075785890659607511040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (41501831060714964075413504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (794515355621 : Int) * (41501831060714964075413504 : Int) = (9607697025143223134296875 : Int) * 15702209312855689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P07AtanValue.hi) = N3.frac (9607697025143223134296875) (41501831060714964075413504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (41501831060714964075413504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10323209076967891432067511473249 : Int) * 41501831060714964075413504 + (9607697025143223134296875 : Int) * 10790476075785890659607511040000) * (10790476075785890659607511040000 : Int) = (-7825207850430653417150323973249 : Int) * 10790476075785890659607511040000 * 41501831060714964075413504 := rfl
  have hBridge77 : ((q11EdgeS002G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P07AtanValue.hi)) = N3.frac (-7825207850430653417150323973249) (10790476075785890659607511040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21580952151571781319215022080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-797361206393 : Int) * 21580952151571781319215022080000 ≤ (-15650415700904951355605484994099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13813522565386409541198912946176 rfl
  have hInt80 : (-15650415700904951355605484994099 : Int) * 1099511627776 < ((-797361206393 : Int)+1) * 21580952151571781319215022080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7767429586185371778016109133823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P07AtanValue.lo))) = N3.frac (-797361206393) 1099511627776 := root129_rdn_cert (-797361206393 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10790476075785890659607511040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-797361206390 : Int)-1) * 10790476075785890659607511040000 < (-7825207850430653417150323973249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9319638462814270306487187275775 rfl
  have hInt84 : (-7825207850430653417150323973249 : Int) * 1099511627776 ≤ (-797361206390 : Int) * 10790476075785890659607511040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1470837612971620353120323764224 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P07AtanValue.hi))) = N3.frac (-797361206390) 1099511627776 := root129_rup_cert (-797361206390 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P07.g.lo = N3.frac (-797361206393) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-797361206393 : Int) * 1099511627776 = (-797361206393 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P07AtanValue.lo))) = q11EdgeS002G011082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P07.g.hi = N3.frac (-398680603195) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-797361206390 : Int) * 549755813888 = (-398680603195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P07AtanValue.hi))) = q11EdgeS002G011082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P07.l.lo = N3.frac (540960890455) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (540960890455 : Int) * 2199023255552 = (540960890455 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.lo) = q11EdgeS002G011082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P07.l.hi = N3.frac (270480445229) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (270480445229 : Int) * 1099511627776 = (270480445229 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P07LogValue.hi) = q11EdgeS002G011082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P07.a.lo = N3.frac (198628838905) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (198628838905 : Int) * 137438953472 = (198628838905 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G011082P07AtanValue.lo = q11EdgeS002G011082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P07.a.hi = N3.frac (794515355621) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (794515355621 : Int) * 549755813888 = (794515355621 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G011082P07AtanValue.hi = q11EdgeS002G011082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P07_exact : edge (q11EdgeS002G011082X - pinnedEdge 7) q11EdgeS002G011082Y = q11EdgeS002G011082P07 := by
  rw [q11EdgeS002G011082P07U_exact]
  exact q11EdgeS002G011082P07AtU_exact

end Li2Lean.P0.Q11Data
end
