/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G001.Coordinates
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
def q11EdgeS000G001082P07U : Rat := ((200218486269106287947 : Rat) / 156250206815318155625)
def q11EdgeS000G001082P07LogArgument : Rat := ((40087611706425106275490986321613677474809 : Rat) / 24414127129829696208636312391751719140625)
def q11EdgeS000G001082P07AtanArgument : Rat := ((200218486269106287947 : Rat) / 411658271875000000)
theorem q11EdgeS000G001082P07U_exact : q11EdgeS000G001082X - pinnedEdge 7 = q11EdgeS000G001082P07U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156250206815318155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (36 : Int) * 1250001654522545245000) * (156250206815318155625 : Int) = (200218486269106287947 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 7) = N3.frac (200218486269106287947) (156250206815318155625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P07U = N3.frac (200218486269106287947) (156250206815318155625) := rfl
  have hInt9 : (156250206815318155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156250206815318155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200218486269106287947 : Int) * 156250206815318155625 = (200218486269106287947 : Int) * 156250206815318155625 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 7) = q11EdgeS000G001082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P07LogArgument_exact : q11EdgeS000G001082P07U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P07LogArgument := by
  have hBridge1 : q11EdgeS000G001082P07U = N3.frac (200218486269106287947) (156250206815318155625) := rfl
  have hInt2 : (156250206815318155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156250206815318155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200218486269106287947 : Int) * (200218486269106287947 : Int) * (24414127129829696208636312391751719140625 : Int) = (40087442243892303164074970696613677474809 : Int) * 156250206815318155625 * 156250206815318155625 := rfl
  have hBridge6 : (q11EdgeS000G001082P07U * q11EdgeS000G001082P07U) = N3.frac (40087442243892303164074970696613677474809) (24414127129829696208636312391751719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07U ^ 2) = (q11EdgeS000G001082P07U * q11EdgeS000G001082P07U) := pow_two q11EdgeS000G001082P07U
  have hBridge8 : (q11EdgeS000G001082P07U ^ 2) = N3.frac (40087442243892303164074970696613677474809) (24414127129829696208636312391751719140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt10 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658653235000000 : Int) * (658653235000000 : Int) * (62500165452364022294108959722884401 : Int) = (433824083975965225000000000000 : Int) * 250000330904509049 * 250000330904509049 := rfl
  have hBridge14 : (q11EdgeS000G001082Y * q11EdgeS000G001082Y) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G001082Y ^ 2) = (q11EdgeS000G001082Y * q11EdgeS000G001082Y) := pow_two q11EdgeS000G001082Y
  have hBridge16 : (q11EdgeS000G001082Y ^ 2) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := hBridge15.trans hBridge14
  have hInt17 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40087442243892303164074970696613677474809 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 24414127129829696208636312391751719140625) * (24414127129829696208636312391751719140625 : Int) = (40087611706425106275490986321613677474809 : Int) * 24414127129829696208636312391751719140625 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P07U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (40087611706425106275490986321613677474809) (24414127129829696208636312391751719140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P07LogArgument = N3.frac (40087611706425106275490986321613677474809) (24414127129829696208636312391751719140625) := rfl
  have hInt23 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40087611706425106275490986321613677474809 : Int) * 24414127129829696208636312391751719140625 = (40087611706425106275490986321613677474809 : Int) * 24414127129829696208636312391751719140625 := rfl
  have hBridge26 : ((q11EdgeS000G001082P07U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P07AtanArgument_exact : q11EdgeS000G001082P07U / q11EdgeS000G001082Y = q11EdgeS000G001082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P07U = N3.frac (200218486269106287947) (156250206815318155625) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (156250206815318155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (411658271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200218486269106287947 : Int) * 250000330904509049 * (411658271875000000 : Int) = (200218486269106287947 : Int) * 156250206815318155625 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P07U / q11EdgeS000G001082Y) = N3.frac (200218486269106287947) (411658271875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P07AtanArgument = N3.frac (200218486269106287947) (411658271875000000) := rfl
  have hInt10 : (411658271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (411658271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200218486269106287947 : Int) * 411658271875000000 = (200218486269106287947 : Int) * 411658271875000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P07U / q11EdgeS000G001082Y) = q11EdgeS000G001082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P07LogK : Int := 1
def q11EdgeS000G001082P07LogDown : Rat := ((56418148505 : Rat) / 68719476736)
def q11EdgeS000G001082P07LogUp : Rat := ((902690376081 : Rat) / 1099511627776)
def q11EdgeS000G001082P07LogY : Rat := ((-12301328231 : Rat) / 125137625241)
theorem q11EdgeS000G001082P07LogK_exact : logRed q11EdgeS000G001082P07LogArgument = q11EdgeS000G001082P07LogK := by
  have hBridge1 : q11EdgeS000G001082P07LogArgument = N3.frac (40087611706425106275490986321613677474809) (24414127129829696208636312391751719140625) := rfl
  have hInt2 : (24414127129829696208636312391751719140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (103623793579893306771198177821732881839 : Int) * 40087611706425106275490986321613677474809 + (-170148634783753034929500546012771358934 : Int) * 24414127129829696208636312391751719140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P07LogArgument.num = (40087611706425106275490986321613677474809 : Int) ∧ q11EdgeS000G001082P07LogArgument.den = (24414127129829696208636312391751719140625 : Nat) := N3.canonical hInt2 (103623793579893306771198177821732881839) (-170148634783753034929500546012771358934) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40087611706425106275490986321613677474809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40087611706425106275490986321613677474809 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40087611706425106275490986321613677474809 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24414127129829696208636312391751719140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24414127129829696208636312391751719140625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24414127129829696208636312391751719140625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40087611706425106275490986321613677474809 : Int) * 1 * (24414127129829696208636312391751719140625 : Int) = (40087611706425106275490986321613677474809 : Int) * 24414127129829696208636312391751719140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P07LogArgument / pow2z (0 : Int)) = N3.frac (40087611706425106275490986321613677474809) (24414127129829696208636312391751719140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24414127129829696208636312391751719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24414127129829696208636312391751719140624 rfl
  have hInt41 : (4 : Int) * 24414127129829696208636312391751719140625 < (40087611706425106275490986321613677474809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22606326599956533991927709397834155861926 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G001082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40087611706425106275490986321613677474809 : Int) - (Nat.log2 24414127129829696208636312391751719140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G001082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G001082P07LogDown_exact : rdn (q11EdgeS000G001082P07LogArgument / pow2z q11EdgeS000G001082P07LogK) = q11EdgeS000G001082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogArgument = N3.frac (40087611706425106275490986321613677474809) (24414127129829696208636312391751719140625) := rfl
  have hInt10 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48828254259659392417272624783503438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40087611706425106275490986321613677474809 : Int) * 1 * (48828254259659392417272624783503438281250 : Int) = (40087611706425106275490986321613677474809 : Int) * 24414127129829696208636312391751719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P07LogArgument / pow2z q11EdgeS000G001082P07LogK) = N3.frac (40087611706425106275490986321613677474809) (48828254259659392417272624783503438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48828254259659392417272624783503438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902690376080 : Int) * 48828254259659392417272624783503438281250 ≤ (40087611706425106275490986321613677474809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1902724946761110383757889278077512194784 rfl
  have hInt18 : (40087611706425106275490986321613677474809 : Int) * 1099511627776 < ((902690376080 : Int)+1) * 48828254259659392417272624783503438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46925529312898282033514735505425926086465 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P07LogArgument / pow2z q11EdgeS000G001082P07LogK)) = N3.frac (902690376080) 1099511627776 := root129_rdn_cert (902690376080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P07LogDown = N3.frac (56418148505) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902690376080 : Int) * 68719476736 = (56418148505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P07LogArgument / pow2z q11EdgeS000G001082P07LogK)) = q11EdgeS000G001082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P07LogUp_exact : rup (q11EdgeS000G001082P07LogArgument / pow2z q11EdgeS000G001082P07LogK) = q11EdgeS000G001082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogArgument = N3.frac (40087611706425106275490986321613677474809) (24414127129829696208636312391751719140625) := rfl
  have hInt10 : (24414127129829696208636312391751719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48828254259659392417272624783503438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40087611706425106275490986321613677474809 : Int) * 1 * (48828254259659392417272624783503438281250 : Int) = (40087611706425106275490986321613677474809 : Int) * 24414127129829696208636312391751719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P07LogArgument / pow2z q11EdgeS000G001082P07LogK) = N3.frac (40087611706425106275490986321613677474809) (48828254259659392417272624783503438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48828254259659392417272624783503438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902690376081 : Int)-1) * 48828254259659392417272624783503438281250 < (40087611706425106275490986321613677474809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1902724946761110383757889278077512194783 rfl
  have hInt18 : (40087611706425106275490986321613677474809 : Int) * 1099511627776 ≤ (902690376081 : Int) * 48828254259659392417272624783503438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46925529312898282033514735505425926086466 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P07LogArgument / pow2z q11EdgeS000G001082P07LogK)) = N3.frac (902690376081) 1099511627776 := root129_rup_cert (902690376081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P07LogUp = N3.frac (902690376081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902690376081 : Int) * 1099511627776 = (902690376081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P07LogArgument / pow2z q11EdgeS000G001082P07LogK)) = q11EdgeS000G001082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P07LogY_exact : logCoordinate q11EdgeS000G001082P07LogDown = q11EdgeS000G001082P07LogY := by
  have hBridge1 : q11EdgeS000G001082P07LogDown = N3.frac (56418148505) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56418148505 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12301328231 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P07LogDown - (1 : Rat)) = N3.frac (-12301328231) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56418148505 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (125137625241 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P07LogDown + (1 : Rat)) = N3.frac (125137625241) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12301328231 : Int) * 68719476736 * (125137625241 : Int) = (-12301328231 : Int) * 68719476736 * (125137625241 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P07LogDown - (1 : Rat)) / (q11EdgeS000G001082P07LogDown + (1 : Rat))) = N3.frac (-12301328231) (125137625241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P07LogDown = ((q11EdgeS000G001082P07LogDown - (1 : Rat)) / (q11EdgeS000G001082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P07LogDown = N3.frac (-12301328231) (125137625241) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt23 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12301328231 : Int) * 125137625241 = (-12301328231 : Int) * 125137625241 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P07LogDown = q11EdgeS000G001082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P07LogH0 : Rat := ((40411234533062336296074133288183818811648316415275385232599946898208258659917816447491672430934191991727622023148 : Rat) / 40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265)
def q11EdgeS000G001082P07LogH1 : Rat := ((862439071590256571543212260052424621184786903562494535302705955930142892575915487539498803 : Rat) / 2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065)
def q11EdgeS000G001082P07LogH2 : Rat := ((33081530858346367203604029504218316423349891594725695641972020143968 : Rat) / 164265240658311927856818419620941611532694006506575886062785837193865)
def q11EdgeS000G001082P07LogH3 : Rat := ((301980816558307420417363567827964807569026399 : Rat) / 2097972793072639040884296516886019016378944133)
def q11EdgeS000G001082P07LogH4 : Rat := ((2143402245021577057940 : Rat) / 19139297528947395932099)
def q11EdgeS000G001082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P07LogP1 : Rat := ((151322676246797589361 : Rat) / 15659425250956960308081)
def q11EdgeS000G001082P07LogP2 : Rat := ((22898552346493119365820350186400780388321 : Rat) / 245217599190308459324138553921742482433902561)
def q11EdgeS000G001082P07LogP3 : Rat := ((3465070223248725556994530187120952421049612471842788278252881 : Rat) / 3839966664739759352497053965164868841024015736517358375493694895441)
def q11EdgeS000G001082P07LogP4 : Rat := ((524343699565085542938370390659645318466101394451646405000699194075074731553199041 : Rat) / 60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721)
def q11EdgeS000G001082P07LogP5 : Rat := ((79345091891335541575638646712724603805702973516457648956952497150218109895835653048007442646617002801 : Rat) / 941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401)
def q11EdgeS000G001082P07LogP6 : Rat := ((12006711652044972771543536253237099951647517317188801768686033696278830730762984093090060674088016060518357569121784800161 : Rat) / 14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481)
theorem q11EdgeS000G001082P07LogH6_exact : hsum (q11EdgeS000G001082P07LogY ^ 2) 6 0 = q11EdgeS000G001082P07LogH6 := by
  have hBridge1 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt2 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge6 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge8 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P07LogH5_exact : hsum (q11EdgeS000G001082P07LogY ^ 2) 5 1 = q11EdgeS000G001082P07LogH5 := by
  have hBridge1 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt2 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge6 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge8 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151322676246797589361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15659425250956960308081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH6)) = q11EdgeS000G001082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 5 0 q11EdgeS000G001082P07LogH6 q11EdgeS000G001082P07LogH5 q11EdgeS000G001082P07LogH6_exact hBridge32
theorem q11EdgeS000G001082P07LogH4_exact : hsum (q11EdgeS000G001082P07LogY ^ 2) 4 2 = q11EdgeS000G001082P07LogH4 := by
  have hBridge1 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt2 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge6 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge8 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogH4 = N3.frac (2143402245021577057940) (19139297528947395932099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172253677760526563388891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151322676246797589361 : Int) * (1 : Int) * (172253677760526563388891 : Int) = (151322676246797589361 : Int) * 15659425250956960308081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH5) = N3.frac (151322676246797589361) (172253677760526563388891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172253677760526563388891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19139297528947395932099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172253677760526563388891 + (151322676246797589361 : Int) * 9) * (19139297528947395932099 : Int) = (2143402245021577057940 : Int) * 9 * 172253677760526563388891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH5)) = N3.frac (2143402245021577057940) (19139297528947395932099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19139297528947395932099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19139297528947395932099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2143402245021577057940 : Int) * 19139297528947395932099 = (2143402245021577057940 : Int) * 19139297528947395932099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH5)) = q11EdgeS000G001082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 4 1 q11EdgeS000G001082P07LogH5 q11EdgeS000G001082P07LogH4 q11EdgeS000G001082P07LogH5_exact hBridge32
theorem q11EdgeS000G001082P07LogH3_exact : hsum (q11EdgeS000G001082P07LogY ^ 2) 3 3 = q11EdgeS000G001082P07LogH3 := by
  have hBridge1 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt2 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge6 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge8 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogH3 = N3.frac (301980816558307420417363567827964807569026399) (2097972793072639040884296516886019016378944133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P07LogH4 = N3.frac (2143402245021577057940) (19139297528947395932099) := rfl
  have hInt19 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19139297528947395932099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299710399010377005840613788126574145196992019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151322676246797589361 : Int) * (2143402245021577057940 : Int) * (299710399010377005840613788126574145196992019 : Int) = (324345363990059225249968528770094624576340 : Int) * 15659425250956960308081 * 19139297528947395932099 := rfl
  have hBridge23 : ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH4) = N3.frac (324345363990059225249968528770094624576340) (299710399010377005840613788126574145196992019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299710399010377005840613788126574145196992019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2097972793072639040884296516886019016378944133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299710399010377005840613788126574145196992019 + (324345363990059225249968528770094624576340 : Int) * 7) * (2097972793072639040884296516886019016378944133 : Int) = (301980816558307420417363567827964807569026399 : Int) * 7 * 299710399010377005840613788126574145196992019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH4)) = N3.frac (301980816558307420417363567827964807569026399) (2097972793072639040884296516886019016378944133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2097972793072639040884296516886019016378944133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2097972793072639040884296516886019016378944133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301980816558307420417363567827964807569026399 : Int) * 2097972793072639040884296516886019016378944133 = (301980816558307420417363567827964807569026399 : Int) * 2097972793072639040884296516886019016378944133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH4)) = q11EdgeS000G001082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 3 2 q11EdgeS000G001082P07LogH4 q11EdgeS000G001082P07LogH3 q11EdgeS000G001082P07LogH4_exact hBridge32
theorem q11EdgeS000G001082P07LogH2_exact : hsum (q11EdgeS000G001082P07LogY ^ 2) 2 4 = q11EdgeS000G001082P07LogH2 := by
  have hBridge1 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt2 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge6 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge8 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogH2 = N3.frac (33081530858346367203604029504218316423349891594725695641972020143968) (164265240658311927856818419620941611532694006506575886062785837193865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P07LogH3 = N3.frac (301980816558307420417363567827964807569026399) (2097972793072639040884296516886019016378944133) := rfl
  have hInt19 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2097972793072639040884296516886019016378944133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32853048131662385571363683924188322306538801301315177212557167438773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151322676246797589361 : Int) * (301980816558307420417363567827964807569026399 : Int) * (32853048131662385571363683924188322306538801301315177212557167438773 : Int) = (45696545336796326448069116005998823362218058682103685882970541039 : Int) * 15659425250956960308081 * 2097972793072639040884296516886019016378944133 := rfl
  have hBridge23 : ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH3) = N3.frac (45696545336796326448069116005998823362218058682103685882970541039) (32853048131662385571363683924188322306538801301315177212557167438773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32853048131662385571363683924188322306538801301315177212557167438773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164265240658311927856818419620941611532694006506575886062785837193865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32853048131662385571363683924188322306538801301315177212557167438773 + (45696545336796326448069116005998823362218058682103685882970541039 : Int) * 5) * (164265240658311927856818419620941611532694006506575886062785837193865 : Int) = (33081530858346367203604029504218316423349891594725695641972020143968 : Int) * 5 * 32853048131662385571363683924188322306538801301315177212557167438773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH3)) = N3.frac (33081530858346367203604029504218316423349891594725695641972020143968) (164265240658311927856818419620941611532694006506575886062785837193865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164265240658311927856818419620941611532694006506575886062785837193865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164265240658311927856818419620941611532694006506575886062785837193865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33081530858346367203604029504218316423349891594725695641972020143968 : Int) * 164265240658311927856818419620941611532694006506575886062785837193865 = (33081530858346367203604029504218316423349891594725695641972020143968 : Int) * 164265240658311927856818419620941611532694006506575886062785837193865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH3)) = q11EdgeS000G001082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 2 3 q11EdgeS000G001082P07LogH3 q11EdgeS000G001082P07LogH2 q11EdgeS000G001082P07LogH3_exact hBridge32
theorem q11EdgeS000G001082P07LogH1_exact : hsum (q11EdgeS000G001082P07LogY ^ 2) 1 5 = q11EdgeS000G001082P07LogH1 := by
  have hBridge1 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt2 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge6 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge8 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogH1 = N3.frac (862439071590256571543212260052424621184786903562494535302705955930142892575915487539498803) (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P07LogH2 = N3.frac (33081530858346367203604029504218316423349891594725695641972020143968) (164265240658311927856818419620941611532694006506575886062785837193865) := rfl
  have hInt19 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164265240658311927856818419620941611532694006506575886062785837193865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151322676246797589361 : Int) * (33081530858346367203604029504218316423349891594725695641972020143968 : Int) * (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 : Int) = (5005985783825991288339415181582454082223054954368468528323721671793620922110634565124448 : Int) * 15659425250956960308081 * 164265240658311927856818419620941611532694006506575886062785837193865 := rfl
  have hBridge23 : ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH2) = N3.frac (5005985783825991288339415181582454082223054954368468528323721671793620922110634565124448) (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 + (5005985783825991288339415181582454082223054954368468528323721671793620922110634565124448 : Int) * 3) * (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 : Int) = (862439071590256571543212260052424621184786903562494535302705955930142892575915487539498803 : Int) * 3 * 2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH2)) = N3.frac (862439071590256571543212260052424621184786903562494535302705955930142892575915487539498803) (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (862439071590256571543212260052424621184786903562494535302705955930142892575915487539498803 : Int) * 2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 = (862439071590256571543212260052424621184786903562494535302705955930142892575915487539498803 : Int) * 2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH2)) = q11EdgeS000G001082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 1 4 q11EdgeS000G001082P07LogH2 q11EdgeS000G001082P07LogH1 q11EdgeS000G001082P07LogH2_exact hBridge32
theorem q11EdgeS000G001082P07LogH0_exact : hsum (q11EdgeS000G001082P07LogY ^ 2) 0 6 = q11EdgeS000G001082P07LogH0 := by
  have hBridge1 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt2 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge6 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge8 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P07LogH0 = N3.frac (40411234533062336296074133288183818811648316415275385232599946898208258659917816447491672430934191991727622023148) (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P07LogH1 = N3.frac (862439071590256571543212260052424621184786903562494535302705955930142892575915487539498803) (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065) := rfl
  have hInt19 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151322676246797589361 : Int) * (862439071590256571543212260052424621184786903562494535302705955930142892575915487539498803 : Int) * (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 : Int) = (130506588412841083771718551419494211389247280728399625843089169616931033910744433128325140581170165850545034883 : Int) * 15659425250956960308081 * 2572299257419291740764618534612526501307691545824378200323146702775047814961414558923123065 := rfl
  have hBridge23 : ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH1) = N3.frac (130506588412841083771718551419494211389247280728399625843089169616931033910744433128325140581170165850545034883) (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 + (130506588412841083771718551419494211389247280728399625843089169616931033910744433128325140581170165850545034883 : Int) * 1) * (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 : Int) = (40411234533062336296074133288183818811648316415275385232599946898208258659917816447491672430934191991727622023148 : Int) * 1 * 40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH1)) = N3.frac (40411234533062336296074133288183818811648316415275385232599946898208258659917816447491672430934191991727622023148) (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40411234533062336296074133288183818811648316415275385232599946898208258659917816447491672430934191991727622023148 : Int) * 40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 = (40411234533062336296074133288183818811648316415275385232599946898208258659917816447491672430934191991727622023148 : Int) * 40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P07LogY ^ 2) * q11EdgeS000G001082P07LogH1)) = q11EdgeS000G001082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 0 5 q11EdgeS000G001082P07LogH1 q11EdgeS000G001082P07LogH0 q11EdgeS000G001082P07LogH1_exact hBridge32
theorem q11EdgeS000G001082P07LogP0_exact : (q11EdgeS000G001082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P07LogP0 := by
  have hBridge1 : q11EdgeS000G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P07LogP1_exact : (q11EdgeS000G001082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P07LogP1 := by
  have hBridge1 : q11EdgeS000G001082P07LogP1 = N3.frac (151322676246797589361) (15659425250956960308081) := rfl
  have hBridge2 : q11EdgeS000G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt4 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge8 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge10 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (151322676246797589361 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 1 * 15659425250956960308081 := rfl
  have hBridge15 : (q11EdgeS000G001082P07LogP0 * (q11EdgeS000G001082P07LogY ^ 2)) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151322676246797589361 : Int) * 15659425250956960308081 = (151322676246797589361 : Int) * 15659425250956960308081 := rfl
  have hBridge19 : (q11EdgeS000G001082P07LogP0 * (q11EdgeS000G001082P07LogY ^ 2)) = q11EdgeS000G001082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 0 q11EdgeS000G001082P07LogP0 q11EdgeS000G001082P07LogP1 q11EdgeS000G001082P07LogP0_exact hBridge19
theorem q11EdgeS000G001082P07LogP2_exact : (q11EdgeS000G001082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P07LogP2 := by
  have hBridge1 : q11EdgeS000G001082P07LogP2 = N3.frac (22898552346493119365820350186400780388321) (245217599190308459324138553921742482433902561) := rfl
  have hBridge2 : q11EdgeS000G001082P07LogP1 = N3.frac (151322676246797589361) (15659425250956960308081) := rfl
  have hBridge3 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt4 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge8 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge10 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge9.trans hBridge8
  have hInt11 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245217599190308459324138553921742482433902561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151322676246797589361 : Int) * (151322676246797589361 : Int) * (245217599190308459324138553921742482433902561 : Int) = (22898552346493119365820350186400780388321 : Int) * 15659425250956960308081 * 15659425250956960308081 := rfl
  have hBridge15 : (q11EdgeS000G001082P07LogP1 * (q11EdgeS000G001082P07LogY ^ 2)) = N3.frac (22898552346493119365820350186400780388321) (245217599190308459324138553921742482433902561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245217599190308459324138553921742482433902561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245217599190308459324138553921742482433902561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22898552346493119365820350186400780388321 : Int) * 245217599190308459324138553921742482433902561 = (22898552346493119365820350186400780388321 : Int) * 245217599190308459324138553921742482433902561 := rfl
  have hBridge19 : (q11EdgeS000G001082P07LogP1 * (q11EdgeS000G001082P07LogY ^ 2)) = q11EdgeS000G001082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 1 q11EdgeS000G001082P07LogP1 q11EdgeS000G001082P07LogP2 q11EdgeS000G001082P07LogP1_exact hBridge19
theorem q11EdgeS000G001082P07LogP3_exact : (q11EdgeS000G001082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P07LogP3 := by
  have hBridge1 : q11EdgeS000G001082P07LogP3 = N3.frac (3465070223248725556994530187120952421049612471842788278252881) (3839966664739759352497053965164868841024015736517358375493694895441) := rfl
  have hBridge2 : q11EdgeS000G001082P07LogP2 = N3.frac (22898552346493119365820350186400780388321) (245217599190308459324138553921742482433902561) := rfl
  have hBridge3 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt4 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge8 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge10 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge9.trans hBridge8
  have hInt11 : (245217599190308459324138553921742482433902561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3839966664739759352497053965164868841024015736517358375493694895441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22898552346493119365820350186400780388321 : Int) * (151322676246797589361 : Int) * (3839966664739759352497053965164868841024015736517358375493694895441 : Int) = (3465070223248725556994530187120952421049612471842788278252881 : Int) * 245217599190308459324138553921742482433902561 * 15659425250956960308081 := rfl
  have hBridge15 : (q11EdgeS000G001082P07LogP2 * (q11EdgeS000G001082P07LogY ^ 2)) = N3.frac (3465070223248725556994530187120952421049612471842788278252881) (3839966664739759352497053965164868841024015736517358375493694895441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3839966664739759352497053965164868841024015736517358375493694895441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3839966664739759352497053965164868841024015736517358375493694895441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3465070223248725556994530187120952421049612471842788278252881 : Int) * 3839966664739759352497053965164868841024015736517358375493694895441 = (3465070223248725556994530187120952421049612471842788278252881 : Int) * 3839966664739759352497053965164868841024015736517358375493694895441 := rfl
  have hBridge19 : (q11EdgeS000G001082P07LogP2 * (q11EdgeS000G001082P07LogY ^ 2)) = q11EdgeS000G001082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 2 q11EdgeS000G001082P07LogP2 q11EdgeS000G001082P07LogP3 q11EdgeS000G001082P07LogP2_exact hBridge19
theorem q11EdgeS000G001082P07LogP4_exact : (q11EdgeS000G001082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P07LogP4 := by
  have hBridge1 : q11EdgeS000G001082P07LogP4 = N3.frac (524343699565085542938370390659645318466101394451646405000699194075074731553199041) (60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721) := rfl
  have hBridge2 : q11EdgeS000G001082P07LogP3 = N3.frac (3465070223248725556994530187120952421049612471842788278252881) (3839966664739759352497053965164868841024015736517358375493694895441) := rfl
  have hBridge3 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt4 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge8 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge10 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge9.trans hBridge8
  have hInt11 : (3839966664739759352497053965164868841024015736517358375493694895441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3465070223248725556994530187120952421049612471842788278252881 : Int) * (151322676246797589361 : Int) * (60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721 : Int) = (524343699565085542938370390659645318466101394451646405000699194075074731553199041 : Int) * 3839966664739759352497053965164868841024015736517358375493694895441 * 15659425250956960308081 := rfl
  have hBridge15 : (q11EdgeS000G001082P07LogP3 * (q11EdgeS000G001082P07LogY ^ 2)) = N3.frac (524343699565085542938370390659645318466101394451646405000699194075074731553199041) (60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524343699565085542938370390659645318466101394451646405000699194075074731553199041 : Int) * 60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721 = (524343699565085542938370390659645318466101394451646405000699194075074731553199041 : Int) * 60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721 := rfl
  have hBridge19 : (q11EdgeS000G001082P07LogP3 * (q11EdgeS000G001082P07LogY ^ 2)) = q11EdgeS000G001082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 3 q11EdgeS000G001082P07LogP3 q11EdgeS000G001082P07LogP4 q11EdgeS000G001082P07LogP3_exact hBridge19
theorem q11EdgeS000G001082P07LogP5_exact : (q11EdgeS000G001082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P07LogP5 := by
  have hBridge1 : q11EdgeS000G001082P07LogP5 = N3.frac (79345091891335541575638646712724603805702973516457648956952497150218109895835653048007442646617002801) (941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401) := rfl
  have hBridge2 : q11EdgeS000G001082P07LogP4 = N3.frac (524343699565085542938370390659645318466101394451646405000699194075074731553199041) (60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721) := rfl
  have hBridge3 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt4 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge8 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge10 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge9.trans hBridge8
  have hInt11 : (60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (524343699565085542938370390659645318466101394451646405000699194075074731553199041 : Int) * (151322676246797589361 : Int) * (941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401 : Int) = (79345091891335541575638646712724603805702973516457648956952497150218109895835653048007442646617002801 : Int) * 60131670952658767965926147562370749381218763408881568319242390454481637232864236442358721 * 15659425250956960308081 := rfl
  have hBridge15 : (q11EdgeS000G001082P07LogP4 * (q11EdgeS000G001082P07LogY ^ 2)) = N3.frac (79345091891335541575638646712724603805702973516457648956952497150218109895835653048007442646617002801) (941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79345091891335541575638646712724603805702973516457648956952497150218109895835653048007442646617002801 : Int) * 941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401 = (79345091891335541575638646712724603805702973516457648956952497150218109895835653048007442646617002801 : Int) * 941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401 := rfl
  have hBridge19 : (q11EdgeS000G001082P07LogP4 * (q11EdgeS000G001082P07LogY ^ 2)) = q11EdgeS000G001082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 4 q11EdgeS000G001082P07LogP4 q11EdgeS000G001082P07LogP5 q11EdgeS000G001082P07LogP4_exact hBridge19
theorem q11EdgeS000G001082P07LogP6_exact : (q11EdgeS000G001082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P07LogP6 := by
  have hBridge1 : q11EdgeS000G001082P07LogP6 = N3.frac (12006711652044972771543536253237099951647517317188801768686033696278830730762984093090060674088016060518357569121784800161) (14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481) := rfl
  have hBridge2 : q11EdgeS000G001082P07LogP5 = N3.frac (79345091891335541575638646712724603805702973516457648956952497150218109895835653048007442646617002801) (941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401) := rfl
  have hBridge3 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hInt4 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge8 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge10 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge9.trans hBridge8
  have hInt11 : (941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79345091891335541575638646712724603805702973516457648956952497150218109895835653048007442646617002801 : Int) * (151322676246797589361 : Int) * (14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481 : Int) = (12006711652044972771543536253237099951647517317188801768686033696278830730762984093090060674088016060518357569121784800161 : Int) * 941627406498299888079796708132153042603458758989410053144965505343693373075489995140961365229031679046477124401 * 15659425250956960308081 := rfl
  have hBridge15 : (q11EdgeS000G001082P07LogP5 * (q11EdgeS000G001082P07LogY ^ 2)) = N3.frac (12006711652044972771543536253237099951647517317188801768686033696278830730762984093090060674088016060518357569121784800161) (14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12006711652044972771543536253237099951647517317188801768686033696278830730762984093090060674088016060518357569121784800161 : Int) * 14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481 = (12006711652044972771543536253237099951647517317188801768686033696278830730762984093090060674088016060518357569121784800161 : Int) * 14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481 := rfl
  have hBridge19 : (q11EdgeS000G001082P07LogP5 * (q11EdgeS000G001082P07LogY ^ 2)) = q11EdgeS000G001082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07LogY ^ 2) 5 q11EdgeS000G001082P07LogP5 q11EdgeS000G001082P07LogP6 q11EdgeS000G001082P07LogP5_exact hBridge19
def q11EdgeS000G001082P07LogPositive : QI := ⟨((272626880139 : Rat) / 549755813888), ((545253760281 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P07LogPositive_exact : logPos q11EdgeS000G001082P07LogArgument q11EdgeS000G001082P07LogK = q11EdgeS000G001082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P07LogArgument q11EdgeS000G001082P07LogK q11EdgeS000G001082P07LogDown q11EdgeS000G001082P07LogUp q11EdgeS000G001082P07LogY q11EdgeS000G001082P07LogH0 q11EdgeS000G001082P07LogP6 q11EdgeS000G001082P07LogPositive
    q11EdgeS000G001082P07LogDown_exact q11EdgeS000G001082P07LogUp_exact q11EdgeS000G001082P07LogY_exact q11EdgeS000G001082P07LogH0_exact q11EdgeS000G001082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P07LogDown = N3.frac (56418148505) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G001082P07LogUp = N3.frac (902690376081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P07LogY = N3.frac (-12301328231) (125137625241) := rfl
  have hBridge7 : q11EdgeS000G001082P07LogH0 = N3.frac (40411234533062336296074133288183818811648316415275385232599946898208258659917816447491672430934191991727622023148) (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265) := rfl
  have hBridge8 : q11EdgeS000G001082P07LogP6 = N3.frac (12006711652044972771543536253237099951647517317188801768686033696278830730762984093090060674088016060518357569121784800161) (14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56418148505 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56418148504 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (125137625241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125137625240 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12301328231 : Int) * 1 < (0 : Int) * 125137625241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12301328230 rfl
  have hBridge16 : q11EdgeS000G001082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082P07LogY) = N3.frac (12301328231) (125137625241) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12301328231) (125137625241))
  have hInt18 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12301328231 : Int) * (40411234533062336296074133288183818811648316415275385232599946898208258659917816447491672430934191991727622023148 : Int) * (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 : Int) = (-497111860211121820361712710286792469065118306362847816001182228308030135570597263605405439212055173651013115255847827891188 : Int) * 125137625241 * 40280727944649495212302414736764324600259069134546985606756857728591327626007072014363347290353021825877076988265 := rfl
  have hBridge22 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0) = N3.frac (-497111860211121820361712710286792469065118306362847816001182228308030135570597263605405439212055173651013115255847827891188) (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-497111860211121820361712710286792469065118306362847816001182228308030135570597263605405439212055173651013115255847827891188 : Int) * (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 : Int) = (-994223720422243640723425420573584938130236612725695632002364456616060271141194527210810878424110347302026230511695655782376 : Int) * 1 * 5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) = N3.frac (-994223720422243640723425420573584938130236612725695632002364456616060271141194527210810878424110347302026230511695655782376) (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1845197329808818096404235669636752606252499726381971573225660020229904872077235720326965913270494066749388682155159790145085973629720295540484921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12301328231 : Int) * (12006711652044972771543536253237099951647517317188801768686033696278830730762984093090060674088016060518357569121784800161 : Int) * (1845197329808818096404235669636752606252499726381971573225660020229904872077235720326965913270494066749388682155159790145085973629720295540484921 : Int) = (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191 : Int) * 125137625241 * 14745343986312591402489068668491087769534922641564079681140798517432086707543816848121466688162098289002392322098035986534499922584481 := rfl
  have hBridge32 : ((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) = N3.frac (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191) (1845197329808818096404235669636752606252499726381971573225660020229904872077235720326965913270494066749388682155159790145085973629720295540484921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (125137625241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12301328231 : Int) * (-12301328231 : Int) * (15659425250956960308081 : Int) = (151322676246797589361 : Int) * 125137625241 * 125137625241 := rfl
  have hBridge37 : (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) = N3.frac (151322676246797589361) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082P07LogY ^ 2) = (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogY) := pow_two q11EdgeS000G001082P07LogY
  have hBridge39 : (q11EdgeS000G001082P07LogY ^ 2) = N3.frac (151322676246797589361) (15659425250956960308081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15659425250956960308081 - (151322676246797589361 : Int) * 1) * (15659425250956960308081 : Int) = (15508102574710162718720 : Int) * 1 * 15659425250956960308081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2)) = N3.frac (15508102574710162718720) (15659425250956960308081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1845197329808818096404235669636752606252499726381971573225660020229904872077235720326965913270494066749388682155159790145085973629720295540484921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15659425250956960308081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1827366522248811907764500712168741048767820718492851784468352085051835812196454396109752487753217502445429089245666742220493779426179196408299520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15508102574710162718720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191 : Int) * 15659425250956960308081 * (1827366522248811907764500712168741048767820718492851784468352085051835812196454396109752487753217502445429089245666742220493779426179196408299520 : Int) = (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191 : Int) * 1845197329808818096404235669636752606252499726381971573225660020229904872077235720326965913270494066749388682155159790145085973629720295540484921 * (15508102574710162718720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))) = N3.frac (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191) (1827366522248811907764500712168741048767820718492851784468352085051835812196454396109752487753217502445429089245666742220493779426179196408299520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1827366522248811907764500712168741048767820718492851784468352085051835812196454396109752487753217502445429089245666742220493779426179196408299520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191 : Int) * (913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760 : Int) = (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191 : Int) * 1 * 1827366522248811907764500712168741048767820718492851784468352085051835812196454396109752487753217502445429089245666742220493779426179196408299520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2)))) = N3.frac (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191) (913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G001082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G001082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G001082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902690376081 : Int) * 68719476736 - (56418148505 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G001082P07LogUp - q11EdgeS000G001082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902690376080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56418148505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (902690376080 : Int) = (1 : Int) * 1099511627776 * (56418148505 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082P07LogUp - q11EdgeS000G001082P07LogDown) / q11EdgeS000G001082P07LogDown) = N3.frac (1) (902690376080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14070722221315851689786655483699306075512219532394958740406311054899135753912698850045094155699774768829803987191633915097802101581579812343906304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-994223720422243640723425420573584938130236612725695632002364456616060271141194527210810878424110347302026230511695655782376 : Int) * 913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760 - (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191 : Int) * 5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865) * (14070722221315851689786655483699306075512219532394958740406311054899135753912698850045094155699774768829803987191633915097802101581579812343906304 : Int) = (-2775334218935535003451934942162989999310098708796251677558704915631554095774962813009292529483210661786454007918240470743745409275306536108566111 : Int) * 5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 * 913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) = N3.frac (-2775334218935535003451934942162989999310098708796251677558704915631554095774962813009292529483210661786454007918240470743745409275306536108566111) (14070722221315851689786655483699306075512219532394958740406311054899135753912698850045094155699774768829803987191633915097802101581579812343906304) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14070722221315851689786655483699306075512219532394958740406311054899135753912698850045094155699774768829803987191633915097802101581579812343906304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2775334218935535003451934942162989999310098708796251677558704915631554095774962813009292529483210661786454007918240470743745409275306536108566111 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14070722221315851689786655483699306075512219532394958740406311054899135753912698850045094155699774768829803987191633915097802101581579812343906304) * (6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 : Int) = (3327249153714999386099473111781688250744653251583628822518161713229354601107522299069996396717362154616968766615872830256526612805017927336345818945127549842709 : Int) * 14070722221315851689786655483699306075512219532394958740406311054899135753912698850045094155699774768829803987191633915097802101581579812343906304 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) + ((q11EdgeS000G001082P07LogK : Rat) * L2.lo)) = N3.frac (3327249153714999386099473111781688250744653251583628822518161713229354601107522299069996396717362154616968766615872830256526612805017927336345818945127549842709) (6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-994223720422243640723425420573584938130236612725695632002364456616060271141194527210810878424110347302026230511695655782376 : Int) * 913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760 + (147698501006777472436214815957517502771770339734995988754200238083452060116005056394132695395661802144035876458790345239327202645191 : Int) * 5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865) * (70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520 : Int) = (-13876671094654929448104630980059772914893035848554405755474335195889623642209962447788597868731356873841338122061020828744073333209676291335471141 : Int) * 5040634637972224722976923308088569716765696524870450891164560659847216047305923182949099522426529259838499216290010524796865 * 913683261124405953882250356084370524383910359246425892234176042525917906098227198054876243876608751222714544622833371110246889713089598204149760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) = N3.frac (-13876671094654929448104630980059772914893035848554405755474335195889623642209962447788597868731356873841338122061020828744073333209676291335471141) (70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902690376080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13876671094654929448104630980059772914893035848554405755474335195889623642209962447788597868731356873841338122061020828744073333209676291335471141 : Int) * 902690376080 + (1 : Int) * 70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520) * (70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520 : Int) = (-13876671094576991748788399162270198151557649907416677017386009221918050606012255343981226684411080287628041939819364443391599320849882295349493797 : Int) * 70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520 * 902690376080 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) + ((q11EdgeS000G001082P07LogUp - q11EdgeS000G001082P07LogDown) / q11EdgeS000G001082P07LogDown)) = N3.frac (-13876671094576991748788399162270198151557649907416677017386009221918050606012255343981226684411080287628041939819364443391599320849882295349493797) (70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13876671094576991748788399162270198151557649907416677017386009221918050606012255343981226684411080287628041939819364443391599320849882295349493797 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520) * (6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 : Int) = (3327249153724601290829471620201805734211924762087691274909316617966988751284962015060037332402952566332900999525107524181552242369551976825255136773106437311211 : Int) * 70353611106579258448933277418496530377561097661974793702031555274495678769563494250225470778498873844149019935958169575489010507907899061719531520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) + ((q11EdgeS000G001082P07LogUp - q11EdgeS000G001082P07LogDown) / q11EdgeS000G001082P07LogDown)) + ((q11EdgeS000G001082P07LogK : Rat) * L2.hi)) = N3.frac (3327249153724601290829471620201805734211924762087691274909316617966988751284962015060037332402952566332900999525107524181552242369551976825255136773106437311211) (6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545253760278 : Int) * 6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 ≤ (3327249153714999386099473111781688250744653251583628822518161713229354601107522299069996396717362154616968766615872830256526612805017927336345818945127549842709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2970540446491853621528668422258259225192311858061458263448727124949416360718904390549530335850066802016408390472176439950699754415784534952971551499545355485184 rfl
  have hInt115 : (3327249153714999386099473111781688250744653251583628822518161713229354601107522299069996396717362154616968766615872830256526612805017927336345818945127549842709 : Int) * 1099511627776 < ((545253760278 : Int)+1) * 6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3738902751385959569783480379401947605553489844626262388371603997877701441859401259229357487111633050369019078395904612399250130753044339799028448500454644514815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) + ((q11EdgeS000G001082P07LogK : Rat) * L2.lo))) = N3.frac (545253760278) 1099511627776 := root129_rdn_cert (545253760278 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545253760281 : Int)-1) * 6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 < (3327249153724601290829471620201805734211924762087691274909316617966988751284962015060037332402952566332900999525107524181552242369551976825255136773106437311211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109059950166961009959787131194312499372697742047249732450403548058362115883337691529394823329337816584547832654082800270822776605751689343774868153707303796735 rfl
  have hInt119 : (3327249153724601290829471620201805734211924762087691274909316617966988751284962015060037332402952566332900999525107524181552242369551976825255136773106437311211 : Int) * 1099511627776 ≤ (545253760281 : Int) * 6709443197877813191312148801660206830745801702687720651820331122827117802578305649778887822961699852385427468868081052349949885168828874752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6600383247710852181352361670465894331373103960640470919369927574768755686694967958249492999632362035800879636213998252079127108563077185408225131846292696203264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) + ((q11EdgeS000G001082P07LogUp - q11EdgeS000G001082P07LogDown) / q11EdgeS000G001082P07LogDown)) + ((q11EdgeS000G001082P07LogK : Rat) * L2.hi))) = N3.frac (545253760281) 1099511627776 := root129_rup_cert (545253760281 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082P07LogPositive.lo = N3.frac (272626880139) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G001082P07LogPositive.hi = N3.frac (545253760281) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545253760278 : Int) * 549755813888 = (272626880139 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) + ((q11EdgeS000G001082P07LogK : Rat) * L2.lo))) = q11EdgeS000G001082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545253760281 : Int) * 1099511627776 = (545253760281 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082P07LogY * q11EdgeS000G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P07LogY) * q11EdgeS000G001082P07LogP6) / ((1 : Rat) - (q11EdgeS000G001082P07LogY ^ 2))))) + ((q11EdgeS000G001082P07LogUp - q11EdgeS000G001082P07LogDown) / q11EdgeS000G001082P07LogDown)) + ((q11EdgeS000G001082P07LogK : Rat) * L2.hi))) = q11EdgeS000G001082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082P07LogValue : QI := ⟨((272626880139 : Rat) / 549755813888), ((545253760281 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P07LogValue_exact : logI q11EdgeS000G001082P07LogArgument = q11EdgeS000G001082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P07LogArgument q11EdgeS000G001082P07LogK q11EdgeS000G001082P07LogPositive q11EdgeS000G001082P07LogValue q11EdgeS000G001082P07LogK_exact q11EdgeS000G001082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P07LogArgument = N3.frac (40087611706425106275490986321613677474809) (24414127129829696208636312391751719140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24414127129829696208636312391751719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24414127129829696208636312391751719140624 rfl
  have hInt7 : (0 : Int) * 24414127129829696208636312391751719140625 < (40087611706425106275490986321613677474809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40087611706425106275490986321613677474808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P07LogPositive.lo = N3.frac (272626880139) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G001082P07LogPositive.hi = N3.frac (545253760281) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G001082P07LogValue.lo = N3.frac (272626880139) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G001082P07LogValue.hi = N3.frac (545253760281) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272626880139 : Int) * 549755813888 = (272626880139 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G001082P07LogPositive.lo = q11EdgeS000G001082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545253760281 : Int) * 1099511627776 = (545253760281 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G001082P07LogPositive.hi = q11EdgeS000G001082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P07AtanMagnitude : Rat := ((200218486269106287947 : Rat) / 411658271875000000)
def q11EdgeS000G001082P07AtanReduced : Rat := ((411658271875000000 : Rat) / 200218486269106287947)
def q11EdgeS000G001082P07AtanRatio : Rat := ((411658271875000000 : Rat) / 200218486269106287947)
def q11EdgeS000G001082P07AtanDown : Rat := ((1130322841 : Rat) / 549755813888)
def q11EdgeS000G001082P07AtanUp : Rat := ((2260645683 : Rat) / 1099511627776)
def q11EdgeS000G001082P07AtanIndex : Nat := 0
theorem q11EdgeS000G001082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P07AtanArgument = q11EdgeS000G001082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P07AtanArgument = N3.frac (200218486269106287947) (411658271875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (411658271875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411658271874999999 rfl
  have hInt5 : (0 : Int) * 411658271875000000 ≤ (200218486269106287947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200218486269106287947 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P07AtanMagnitude = N3.frac (200218486269106287947) (411658271875000000) := rfl
  have hInt8 : (411658271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (411658271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200218486269106287947 : Int) * 411658271875000000 = (200218486269106287947 : Int) * 411658271875000000 := rfl
  have hBridge11 : q11EdgeS000G001082P07AtanArgument = q11EdgeS000G001082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P07AtanMagnitude = q11EdgeS000G001082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P07AtanMagnitude = N3.frac (200218486269106287947) (411658271875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (411658271875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411658271874999999 rfl
  have hInt5 : (1 : Int) * 411658271875000000 < (200218486269106287947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199806827997231287946 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (411658271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 411658271875000000 * (200218486269106287947 : Int) = (411658271875000000 : Int) * 1 * (200218486269106287947 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P07AtanMagnitude) = N3.frac (411658271875000000) (200218486269106287947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P07AtanReduced = N3.frac (411658271875000000) (200218486269106287947) := rfl
  have hInt14 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (411658271875000000 : Int) * 200218486269106287947 = (411658271875000000 : Int) * 200218486269106287947 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P07AtanMagnitude) = q11EdgeS000G001082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P07AtanIndex_exact : atIdx q11EdgeS000G001082P07AtanReduced = q11EdgeS000G001082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P07AtanReduced = N3.frac (411658271875000000) (200218486269106287947) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200218486269106287947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200218486269106287946 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (411658271875000000 : Int) * 8 < (1 : Int) * 200218486269106287947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196925220094106287946 rfl
  have hBridge13 : q11EdgeS000G001082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P07AtanIndex]
theorem q11EdgeS000G001082P07AtanRatio_exact : (q11EdgeS000G001082P07AtanReduced - (q11EdgeS000G001082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P07AtanReduced * ((q11EdgeS000G001082P07AtanIndex : Rat) / 4)) = q11EdgeS000G001082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P07AtanReduced = N3.frac (411658271875000000) (200218486269106287947) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((411658271875000000 : Int) * 1 - (0 : Int) * 200218486269106287947) * (200218486269106287947 : Int) = (411658271875000000 : Int) * 200218486269106287947 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P07AtanReduced - ((q11EdgeS000G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (411658271875000000) (200218486269106287947) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (411658271875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200218486269106287947 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P07AtanReduced * ((q11EdgeS000G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P07AtanReduced * ((q11EdgeS000G001082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (411658271875000000 : Int) * 1 * (200218486269106287947 : Int) = (411658271875000000 : Int) * 200218486269106287947 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P07AtanReduced - ((q11EdgeS000G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P07AtanReduced * ((q11EdgeS000G001082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (411658271875000000) (200218486269106287947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P07AtanRatio = N3.frac (411658271875000000) (200218486269106287947) := rfl
  have hInt35 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200218486269106287947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (411658271875000000 : Int) * 200218486269106287947 = (411658271875000000 : Int) * 200218486269106287947 := rfl
  have hBridge38 : ((q11EdgeS000G001082P07AtanReduced - ((q11EdgeS000G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P07AtanReduced * ((q11EdgeS000G001082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P07AtanDown_exact : rdn q11EdgeS000G001082P07AtanRatio = q11EdgeS000G001082P07AtanDown := by
  have hBridge1 : q11EdgeS000G001082P07AtanRatio = N3.frac (411658271875000000) (200218486269106287947) := rfl
  have hInt2 : 0 < (200218486269106287947 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2260645682 : Int) * 200218486269106287947 ≤ (411658271875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155904989753565805146 rfl
  have hInt4 : (411658271875000000 : Int) * 1099511627776 < ((2260645682 : Int)+1) * 200218486269106287947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44313496515540482800 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P07AtanRatio) = N3.frac (2260645682) 1099511627776 := root129_rdn_cert (2260645682 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2260645682 : Int) * 549755813888 = (1130322841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P07AtanRatio) = q11EdgeS000G001082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P07AtanUp_exact : rup q11EdgeS000G001082P07AtanRatio = q11EdgeS000G001082P07AtanUp := by
  have hBridge1 : q11EdgeS000G001082P07AtanRatio = N3.frac (411658271875000000) (200218486269106287947) := rfl
  have hInt2 : 0 < (200218486269106287947 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2260645683 : Int)-1) * 200218486269106287947 < (411658271875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155904989753565805145 rfl
  have hInt4 : (411658271875000000 : Int) * 1099511627776 ≤ (2260645683 : Int) * 200218486269106287947 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44313496515540482801 rfl
  have hBridge5 : (rup q11EdgeS000G001082P07AtanRatio) = N3.frac (2260645683) 1099511627776 := root129_rup_cert (2260645683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P07AtanUp = N3.frac (2260645683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2260645683 : Int) * 1099511627776 = (2260645683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P07AtanRatio) = q11EdgeS000G001082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P07AtanH0 : Rat := ((8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G001082P07AtanH1 : Rat := ((9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G001082P07AtanH2 : Rat := ((19131583105201020908938855519289062627304744867529108143162892416624754517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G001082P07AtanH3 : Rat := ((9043011648316224380068598221657644987702991299679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G001082P07AtanH4 : Rat := ((3324534505272706253640455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G001082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P07AtanP1 : Rat := ((1277629724886311281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G001082P07AtanP2 : Rat := ((1632337713913071451429780574827860961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G001082P07AtanP3 : Rat := ((2085523184348307768725415841959139449937402566833801041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G001082P07AtanP4 : Rat := ((2664526412262952299498656682628758006845533894272415416706896998747843521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G001082P07AtanP5 : Rat := ((3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G001082P07AtanP6 : Rat := ((4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G001082P07AtanH6_exact : hsum (-q11EdgeS000G001082P07AtanDown ^ 2) 6 0 = q11EdgeS000G001082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge8 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (-1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P07AtanH5_exact : hsum (-q11EdgeS000G001082P07AtanDown ^ 2) 5 1 = q11EdgeS000G001082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge8 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (-1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1277629724886311281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH6)) = q11EdgeS000G001082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P07AtanDown ^ 2) 5 0 q11EdgeS000G001082P07AtanH6 q11EdgeS000G001082P07AtanH5 q11EdgeS000G001082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_310530f900e9fbce : q11EdgeS000G001082P07AtanH4 = N3.frac (3324534505272706253640455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanH4_exact : hsum (-q11EdgeS000G001082P07AtanDown ^ 2) 4 2 = q11EdgeS000G001082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge8 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (-1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P07AtanH4 = N3.frac (3324534505272706253640455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_310530f900e9fbce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1277629724886311281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1277629724886311281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH5) = N3.frac (-1277629724886311281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1277629724886311281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324534505272706253640455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH5)) = N3.frac (3324534505272706253640455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324534505272706253640455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324534505272706253640455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH5)) = q11EdgeS000G001082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P07AtanDown ^ 2) 4 1 q11EdgeS000G001082P07AtanH5 q11EdgeS000G001082P07AtanH4 q11EdgeS000G001082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cbaff23109aeb0d4 : q11EdgeS000G001082P07AtanH3 = N3.frac (9043011648316224380068598221657644987702991299679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanH3_exact : hsum (-q11EdgeS000G001082P07AtanDown ^ 2) 3 3 = q11EdgeS000G001082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge8 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (-1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P07AtanH3 = N3.frac (9043011648316224380068598221657644987702991299679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbaff23109aeb0d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P07AtanH4 = N3.frac (3324534505272706253640455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_310530f900e9fbce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1277629724886311281 : Int) * (3324534505272706253640455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4247524105346616671668682050885202584472855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH4) = N3.frac (-4247524105346616671668682050885202584472855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4247524105346616671668682050885202584472855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043011648316224380068598221657644987702991299679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH4)) = N3.frac (9043011648316224380068598221657644987702991299679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043011648316224380068598221657644987702991299679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043011648316224380068598221657644987702991299679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH4)) = q11EdgeS000G001082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P07AtanDown ^ 2) 3 2 q11EdgeS000G001082P07AtanH4 q11EdgeS000G001082P07AtanH3 q11EdgeS000G001082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6634ede6575d2244 : q11EdgeS000G001082P07AtanH2 = N3.frac (19131583105201020908938855519289062627304744867529108143162892416624754517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanH2_exact : hsum (-q11EdgeS000G001082P07AtanDown ^ 2) 2 4 = q11EdgeS000G001082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge8 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (-1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P07AtanH2 = N3.frac (19131583105201020908938855519289062627304744867529108143162892416624754517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6634ede6575d2244
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P07AtanH3 = N3.frac (9043011648316224380068598221657644987702991299679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbaff23109aeb0d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1277629724886311281 : Int) * (9043011648316224380068598221657644987702991299679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11553620484381966057546188570385377945840665440677549524946349378799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH3) = N3.frac (-11553620484381966057546188570385377945840665440677549524946349378799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11553620484381966057546188570385377945840665440677549524946349378799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131583105201020908938855519289062627304744867529108143162892416624754517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH3)) = N3.frac (19131583105201020908938855519289062627304744867529108143162892416624754517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131583105201020908938855519289062627304744867529108143162892416624754517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131583105201020908938855519289062627304744867529108143162892416624754517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH3)) = q11EdgeS000G001082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P07AtanDown ^ 2) 2 3 q11EdgeS000G001082P07AtanH3 q11EdgeS000G001082P07AtanH2 q11EdgeS000G001082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_745381323ab06b76 : q11EdgeS000G001082P07AtanH1 = N3.frac (9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanH1_exact : hsum (-q11EdgeS000G001082P07AtanDown ^ 2) 1 5 = q11EdgeS000G001082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge8 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (-1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P07AtanH1 = N3.frac (9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_745381323ab06b76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P07AtanH2 = N3.frac (19131583105201020908938855519289062627304744867529108143162892416624754517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6634ede6575d2244
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1277629724886311281 : Int) * (19131583105201020908938855519289062627304744867529108143162892416624754517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-24443079259337581237934453714294543146717085355487324999833257868448212694566335180272806277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH2) = N3.frac (-24443079259337581237934453714294543146717085355487324999833257868448212694566335180272806277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-24443079259337581237934453714294543146717085355487324999833257868448212694566335180272806277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH2)) = N3.frac (9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH2)) = q11EdgeS000G001082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P07AtanDown ^ 2) 1 4 q11EdgeS000G001082P07AtanH2 q11EdgeS000G001082P07AtanH1 q11EdgeS000G001082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_268ec4791d3e1bea : q11EdgeS000G001082P07AtanH0 = N3.frac (8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanH0_exact : hsum (-q11EdgeS000G001082P07AtanDown ^ 2) 0 6 = q11EdgeS000G001082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge8 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (-1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P07AtanH0 = N3.frac (8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_268ec4791d3e1bea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P07AtanH1 = N3.frac (9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_745381323ab06b76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1277629724886311281 : Int) * (9636948316642034198224426403928444660012024077140949002084504295783786955211679790213730705364603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12312451626534962766929830145183510558276479377311811917844937975692242763908029927251900203131445975520306856986443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH1) = N3.frac (-12312451626534962766929830145183510558276479377311811917844937975692242763908029927251900203131445975520306856986443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12312451626534962766929830145183510558276479377311811917844937975692242763908029927251900203131445975520306856986443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH1)) = N3.frac (8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P07AtanDown ^ 2)) * q11EdgeS000G001082P07AtanH1)) = q11EdgeS000G001082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P07AtanDown ^ 2) 0 5 q11EdgeS000G001082P07AtanH1 q11EdgeS000G001082P07AtanH0 q11EdgeS000G001082P07AtanH1_exact hBridge33
theorem q11EdgeS000G001082P07AtanP0_exact : (q11EdgeS000G001082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_46cd4bcee5a32db4 : q11EdgeS000G001082P07AtanP1 = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanP1_exact : (q11EdgeS000G001082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P07AtanP1 = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46cd4bcee5a32db4
  have hBridge2 : q11EdgeS000G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge10 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1277629724886311281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P07AtanP0 * (q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1277629724886311281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1277629724886311281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P07AtanP0 * (q11EdgeS000G001082P07AtanDown ^ 2)) = q11EdgeS000G001082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07AtanDown ^ 2) 0 q11EdgeS000G001082P07AtanP0 q11EdgeS000G001082P07AtanP1 q11EdgeS000G001082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_feb45521e547b9b5 : q11EdgeS000G001082P07AtanP2 = N3.frac (1632337713913071451429780574827860961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanP2_exact : (q11EdgeS000G001082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P07AtanP2 = N3.frac (1632337713913071451429780574827860961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_feb45521e547b9b5
  have hBridge2 : q11EdgeS000G001082P07AtanP1 = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46cd4bcee5a32db4
  have hBridge3 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge10 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1277629724886311281 : Int) * (1277629724886311281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1632337713913071451429780574827860961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P07AtanP1 * (q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (1632337713913071451429780574827860961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1632337713913071451429780574827860961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1632337713913071451429780574827860961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P07AtanP1 * (q11EdgeS000G001082P07AtanDown ^ 2)) = q11EdgeS000G001082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07AtanDown ^ 2) 1 q11EdgeS000G001082P07AtanP1 q11EdgeS000G001082P07AtanP2 q11EdgeS000G001082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa65b9a8d953f103 : q11EdgeS000G001082P07AtanP3 = N3.frac (2085523184348307768725415841959139449937402566833801041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanP3_exact : (q11EdgeS000G001082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P07AtanP3 = N3.frac (2085523184348307768725415841959139449937402566833801041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fa65b9a8d953f103
  have hBridge2 : q11EdgeS000G001082P07AtanP2 = N3.frac (1632337713913071451429780574827860961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_feb45521e547b9b5
  have hBridge3 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge10 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1632337713913071451429780574827860961 : Int) * (1277629724886311281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2085523184348307768725415841959139449937402566833801041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P07AtanP2 * (q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (2085523184348307768725415841959139449937402566833801041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2085523184348307768725415841959139449937402566833801041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2085523184348307768725415841959139449937402566833801041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P07AtanP2 * (q11EdgeS000G001082P07AtanDown ^ 2)) = q11EdgeS000G001082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07AtanDown ^ 2) 2 q11EdgeS000G001082P07AtanP2 q11EdgeS000G001082P07AtanP3 q11EdgeS000G001082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_efbfd818b8b6f41c : q11EdgeS000G001082P07AtanP4 = N3.frac (2664526412262952299498656682628758006845533894272415416706896998747843521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanP4_exact : (q11EdgeS000G001082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P07AtanP4 = N3.frac (2664526412262952299498656682628758006845533894272415416706896998747843521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_efbfd818b8b6f41c
  have hBridge2 : q11EdgeS000G001082P07AtanP3 = N3.frac (2085523184348307768725415841959139449937402566833801041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fa65b9a8d953f103
  have hBridge3 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge10 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2085523184348307768725415841959139449937402566833801041 : Int) * (1277629724886311281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2664526412262952299498656682628758006845533894272415416706896998747843521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P07AtanP3 * (q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (2664526412262952299498656682628758006845533894272415416706896998747843521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2664526412262952299498656682628758006845533894272415416706896998747843521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2664526412262952299498656682628758006845533894272415416706896998747843521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P07AtanP3 * (q11EdgeS000G001082P07AtanDown ^ 2)) = q11EdgeS000G001082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07AtanDown ^ 2) 3 q11EdgeS000G001082P07AtanP3 q11EdgeS000G001082P07AtanP4 q11EdgeS000G001082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1ba3dce5b6a9a15 : q11EdgeS000G001082P07AtanP5 = N3.frac (3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanP5_exact : (q11EdgeS000G001082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P07AtanP5 = N3.frac (3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1ba3dce5b6a9a15
  have hBridge2 : q11EdgeS000G001082P07AtanP4 = N3.frac (2664526412262952299498656682628758006845533894272415416706896998747843521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_efbfd818b8b6f41c
  have hBridge3 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge10 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2664526412262952299498656682628758006845533894272415416706896998747843521 : Int) * (1277629724886311281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P07AtanP4 * (q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P07AtanP4 * (q11EdgeS000G001082P07AtanDown ^ 2)) = q11EdgeS000G001082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07AtanDown ^ 2) 4 q11EdgeS000G001082P07AtanP4 q11EdgeS000G001082P07AtanP5 q11EdgeS000G001082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c43603546693888b : q11EdgeS000G001082P07AtanP6 = N3.frac (4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanP6_exact : (q11EdgeS000G001082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P07AtanP6 = N3.frac (4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c43603546693888b
  have hBridge2 : q11EdgeS000G001082P07AtanP5 = N3.frac (3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1ba3dce5b6a9a15
  have hBridge3 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1130322841 : Int) * (1130322841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1277629724886311281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P07AtanDown ^ 2) = (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanDown) := pow_two q11EdgeS000G001082P07AtanDown
  have hBridge10 : (q11EdgeS000G001082P07AtanDown ^ 2) = N3.frac (1277629724886311281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3404278147051825779544745437208285748908754536458183204622080872352274343825674791085060401 : Int) * (1277629724886311281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P07AtanP5 * (q11EdgeS000G001082P07AtanDown ^ 2)) = N3.frac (4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P07AtanP5 * (q11EdgeS000G001082P07AtanDown ^ 2)) = q11EdgeS000G001082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P07AtanDown ^ 2) 5 q11EdgeS000G001082P07AtanP5 q11EdgeS000G001082P07AtanP6 q11EdgeS000G001082P07AtanP5_exact hBridge19
def q11EdgeS000G001082P07AtanSeries : QI := ⟨((38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Rat) / (45045 * 2 ^ 507)), ((38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G001082P07AtanShifted : QI := ⟨((38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Rat) / (45045 * 2 ^ 507)), ((38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G001082P07AtanPositive : QI := ⟨((564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971 : Rat) / (859165191650390625 * 2 ^ 507)), ((564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G001082P07AtanValue : QI := ⟨((1724848183681 : Rat) / 1099511627776), ((1724848183683 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2f8fc14ecaa89fd5 : q11EdgeS000G001082P07AtanSeries.lo = N3.frac (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6aad784b7d7626b : q11EdgeS000G001082P07AtanSeries.hi = N3.frac (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanSeries_exact : atser q11EdgeS000G001082P07AtanRatio = q11EdgeS000G001082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P07AtanRatio q11EdgeS000G001082P07AtanDown q11EdgeS000G001082P07AtanUp q11EdgeS000G001082P07AtanH0 q11EdgeS000G001082P07AtanP6 q11EdgeS000G001082P07AtanSeries
    q11EdgeS000G001082P07AtanDown_exact q11EdgeS000G001082P07AtanUp_exact q11EdgeS000G001082P07AtanH0_exact q11EdgeS000G001082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P07AtanDown = N3.frac (1130322841) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G001082P07AtanUp = N3.frac (2260645683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P07AtanH0 = N3.frac (8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_268ec4791d3e1bea
  have hBridge7 : q11EdgeS000G001082P07AtanP6 = N3.frac (4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c43603546693888b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1130322841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1130322841 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1130322841 : Int) * (8737776581660813175152233002777702613903924704139040141272295700387555567804457517157300432783075761059302302823582529717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (9876508449806118846508302615193653710001010272632524311495942630654146610446102553257046069073895730958787748405394126787686365997 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanH0) = N3.frac (9876508449806118846508302615193653710001010272632524311495942630654146610446102553257046069073895730958787748405394126787686365997) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1130322841 : Int) * (4349406952454305709809648038647808377162406165528179130585558268270397119534419744387331645428966587972683681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4916234023163302752594562940254468563297810455415727700440378215362435428350361922762382509870474177411360248702257721 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanP6) = N3.frac (4916234023163302752594562940254468563297810455415727700440378215362435428350361922762382509870474177411360248702257721) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4916234023163302752594562940254468563297810455415727700440378215362435428350361922762382509870474177411360248702257721 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4916234023163302752594562940254468563297810455415727700440378215362435428350361922762382509870474177411360248702257721 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanP6) / (13 : Rat)) = N3.frac (4916234023163302752594562940254468563297810455415727700440378215362435428350361922762382509870474177411360248702257721) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((9876508449806118846508302615193653710001010272632524311495942630654146610446102553257046069073895730958787748405394126787686365997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4916234023163302752594562940254468563297810455415727700440378215362435428350361922762382509870474177411360248702257721 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanH0) - ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanP6) / (13 : Rat))) = N3.frac (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((9876508449806118846508302615193653710001010272632524311495942630654146610446102553257046069073895730958787748405394126787686365997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4916234023163302752594562940254468563297810455415727700440378215362435428350361922762382509870474177411360248702257721 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (38804889735991186779430204028394642373366987320093110670305458675078152679229258570792028886751841120298087209071446081610486178866367183120223515257970049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanH0) + ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanP6) / (13 : Rat))) = N3.frac (38804889735991186779430204028394642373366987320093110670305458675078152679229258570792028886751841120298087209071446081610486178866367183120223515257970049) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2260645683 : Int) * 549755813888 - (1130322841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G001082P07AtanUp - q11EdgeS000G001082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((38804889735991186779430204028394642373366987320093110670305458675078152679229258570792028886751841120298087209071446081610486178866367183120223515257970049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanH0) + ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P07AtanUp - q11EdgeS000G001082P07AtanDown)) = N3.frac (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P07AtanSeries.lo = N3.frac (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f8fc14ecaa89fd5
  have hBridge52 : q11EdgeS000G001082P07AtanSeries.hi = N3.frac (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6aad784b7d7626b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanH0) - ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanP6) / (13 : Rat))) = q11EdgeS000G001082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanH0) + ((q11EdgeS000G001082P07AtanDown * q11EdgeS000G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P07AtanUp - q11EdgeS000G001082P07AtanDown)) = q11EdgeS000G001082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4780b7b52263f3e3 : q11EdgeS000G001082P07AtanShifted.lo = N3.frac (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe7c42e8c3388502 : q11EdgeS000G001082P07AtanShifted.hi = N3.frac (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanShifted_exact : atanS q11EdgeS000G001082P07AtanReduced = q11EdgeS000G001082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P07AtanReduced q11EdgeS000G001082P07AtanRatio q11EdgeS000G001082P07AtanIndex q11EdgeS000G001082P07AtanSeries q11EdgeS000G001082P07AtanShifted
    q11EdgeS000G001082P07AtanIndex_exact q11EdgeS000G001082P07AtanRatio_exact q11EdgeS000G001082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P07AtanSeries.lo = N3.frac (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f8fc14ecaa89fd5
  have hBridge5 : q11EdgeS000G001082P07AtanSeries.hi = N3.frac (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6aad784b7d7626b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P07AtanSeries.lo) = N3.frac (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P07AtanSeries.hi) = N3.frac (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P07AtanShifted.lo = N3.frac (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4780b7b52263f3e3
  have hBridge17 : q11EdgeS000G001082P07AtanShifted.hi = N3.frac (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe7c42e8c3388502
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P07AtanSeries.lo) = q11EdgeS000G001082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P07AtanSeries.hi) = q11EdgeS000G001082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cdfb2902a3ec6f8a : q11EdgeS000G001082P07AtanPositive.lo = N3.frac (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3325f970d4360fc : q11EdgeS000G001082P07AtanPositive.hi = N3.frac (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P07AtanPositive_exact : atanP q11EdgeS000G001082P07AtanMagnitude = q11EdgeS000G001082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P07AtanMagnitude q11EdgeS000G001082P07AtanReduced q11EdgeS000G001082P07AtanShifted q11EdgeS000G001082P07AtanPositive
    q11EdgeS000G001082P07AtanReduced_exact q11EdgeS000G001082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P07AtanMagnitude = N3.frac (200218486269106287947) (411658271875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (411658271875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411658271874999999 rfl
  have hInt7 : (1 : Int) * 411658271875000000 < (200218486269106287947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199806827997231287946 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P07AtanShifted.lo = N3.frac (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4780b7b52263f3e3
  have hBridge24 : q11EdgeS000G001082P07AtanShifted.hi = N3.frac (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe7c42e8c3388502
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (38804889753156612005136242854393671574542912154376021233823967646080438475899774925178789428538851424557730256055626271108015637890470462474903790114151809 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P07AtanShifted.hi) = N3.frac (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (38804889735991186779430204028394608303865206798405035189984282711611009025402802539799064834930808658620568741063321338299692776480317722393700008611963519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P07AtanShifted.lo) = N3.frac (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P07AtanPositive.lo = N3.frac (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cdfb2902a3ec6f8a
  have hBridge46 : q11EdgeS000G001082P07AtanPositive.hi = N3.frac (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3325f970d4360fc
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P07AtanShifted.hi) = q11EdgeS000G001082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P07AtanShifted.lo) = q11EdgeS000G001082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P07AtanValue_exact : atanI q11EdgeS000G001082P07AtanArgument = q11EdgeS000G001082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P07AtanArgument q11EdgeS000G001082P07AtanMagnitude q11EdgeS000G001082P07AtanPositive q11EdgeS000G001082P07AtanValue
    q11EdgeS000G001082P07AtanMagnitude_exact q11EdgeS000G001082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P07AtanArgument = N3.frac (200218486269106287947) (411658271875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (411658271875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411658271874999999 rfl
  have hInt7 : (0 : Int) * 411658271875000000 ≤ (200218486269106287947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200218486269106287947 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P07AtanPositive.lo = N3.frac (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cdfb2902a3ec6f8a
  have hBridge10 : q11EdgeS000G001082P07AtanPositive.hi = N3.frac (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3325f970d4360fc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724848183681 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 109029223355068876497712390589579454744815858696909351990650372087793913829158517281190763997689018854885401862504688247438705404515967024991948183399505742201263275114496 rfl
  have hInt13 : (564723062947774495284276268020883872095015165132112311799288509569070234658823363121296631310030306977813503399299551669578273394595463021442755209779986890691007561819971 : Int) * 1099511627776 < ((1724848183681 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250955835074329830862502770283465476435844885844130329264903484542797753307190519156106358338298170497804272665146540753074457000536297452759964720075694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P07AtanPositive.lo) = N3.frac (1724848183681) 1099511627776 := root129_rdn_cert (1724848183681 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724848183683 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109029225334107664341446318591519652556584455214145463939734074430399594733929956008580050642716804644096560824636657319873022992937292951551118858864447210190240871350271 rfl
  have hInt17 : (564723062948101899789435149436878809190903568995787896143833164704252343264275955638728835491384812985461131770588563256692222310092036593891327868834022251203851598993597 : Int) * 1099511627776 ≤ (1724848183683 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 250955833095291043018768842281525278624076289326894217315819782200192072402419080428717071693270384708593113703014571680640139412114971526200794044610752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G001082P07AtanPositive.hi) = N3.frac (1724848183683) 1099511627776 := root129_rup_cert (1724848183683 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P07AtanValue.lo = N3.frac (1724848183681) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P07AtanValue.hi = N3.frac (1724848183683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724848183681 : Int) * 1099511627776 = (1724848183681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P07AtanPositive.lo) = q11EdgeS000G001082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724848183683 : Int) * 1099511627776 = (1724848183683 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P07AtanPositive.hi) = q11EdgeS000G001082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P07 : EV := ⟨⟨((-527511508075 : Rat) / 549755813888), ((-263755754037 : Rat) / 274877906944)⟩, ⟨((272626880139 : Rat) / 1099511627776), ((545253760281 : Rat) / 2199023255552)⟩, ⟨((1724848183681 : Rat) / 1099511627776), ((1724848183683 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P07AtU_exact : edge q11EdgeS000G001082P07U q11EdgeS000G001082Y = q11EdgeS000G001082P07 := by
  refine q11Edge082_exact q11EdgeS000G001082P07U q11EdgeS000G001082Y q11EdgeS000G001082P07LogArgument q11EdgeS000G001082P07AtanArgument q11EdgeS000G001082P07LogValue q11EdgeS000G001082P07AtanValue q11EdgeS000G001082P07
    q11EdgeS000G001082P07LogArgument_exact q11EdgeS000G001082P07AtanArgument_exact q11EdgeS000G001082P07LogValue_exact q11EdgeS000G001082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P07U = N3.frac (200218486269106287947) (156250206815318155625) := rfl
  have hBridge5 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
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
  have hInt17 : 0 < (156250206815318155625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156250206815318155624 rfl
  have hInt18 : (0 : Int) * 156250206815318155625 ≤ (200218486269106287947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200218486269106287947 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P07LogValue.lo = N3.frac (272626880139) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G001082P07LogValue.hi = N3.frac (545253760281) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272626880139 : Int) * (1099511627776 : Int) = (272626880139 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.lo) = N3.frac (272626880139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545253760281 : Int) * (2199023255552 : Int) = (545253760281 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.hi) = N3.frac (545253760281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P07AtanValue.lo = N3.frac (1724848183681) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P07AtanValue.hi = N3.frac (1724848183683) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272626880139 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826884747637 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.lo) - (1 : Rat)) = N3.frac (-826884747637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156250206815318155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200218486269106287947 : Int) * (-826884747637 : Int) * (171798919235847114302569840640000 : Int) = (-165557612490892102578584949831239 : Int) * 156250206815318155625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.lo) - (1 : Rat))) = N3.frac (-165557612490892102578584949831239) (171798919235847114302569840640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1724848183681 : Int) * (4294972980896177857564246016 : Int) = (17751200563521325906796875 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P07AtanValue.lo) = N3.frac (17751200563521325906796875) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-165557612490892102578584949831239 : Int) * 4294972980896177857564246016 + (17751200563521325906796875 : Int) * 171798919235847114302569840640000) * (171798919235847114302569840640000 : Int) = (-164847564468351249542313074831239 : Int) * 171798919235847114302569840640000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P07AtanValue.lo)) = N3.frac (-164847564468351249542313074831239) (171798919235847114302569840640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545253760281 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653769495271 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653769495271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156250206815318155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343597838471694228605139681280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200218486269106287947 : Int) * (-1653769495271 : Int) * (343597838471694228605139681280000 : Int) = (-331115224981183549698362580798637 : Int) * 156250206815318155625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.hi) - (1 : Rat))) = N3.frac (-331115224981183549698362580798637) (343597838471694228605139681280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1724848183683 : Int) * (4294972980896177857564246016 : Int) = (17751200563541908820390625 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P07AtanValue.hi) = N3.frac (17751200563541908820390625) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343597838471694228605139681280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343597838471694228605139681280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-331115224981183549698362580798637 : Int) * 4294972980896177857564246016 + (17751200563541908820390625 : Int) * 343597838471694228605139681280000) * (343597838471694228605139681280000 : Int) = (-329695128936100196992731330798637 : Int) * 343597838471694228605139681280000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P07AtanValue.hi)) = N3.frac (-329695128936100196992731330798637) (343597838471694228605139681280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171798919235847114302569840640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1055023016150 : Int) * 171798919235847114302569840640000 ≤ (-164847564468351249542313074831239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7693312578813072134356951105536 rfl
  have hInt80 : (-164847564468351249542313074831239 : Int) * 1099511627776 < ((-1055023016150 : Int)+1) * 171798919235847114302569840640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164105606657034042168212889534463 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P07AtanValue.lo))) = N3.frac (-1055023016150) 1099511627776 := root129_rdn_cert (-1055023016150 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343597838471694228605139681280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1055023016148 : Int)-1) * 343597838471694228605139681280000 < (-329695128936100196992731330798637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334026940158094140826063038578687 rfl
  have hInt84 : (-329695128936100196992731330798637 : Int) * 1099511627776 ≤ (-1055023016148 : Int) * 343597838471694228605139681280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9570898313600087779076642701312 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P07AtanValue.hi))) = N3.frac (-1055023016148) 1099511627776 := root129_rup_cert (-1055023016148 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P07.g.lo = N3.frac (-527511508075) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1055023016150 : Int) * 549755813888 = (-527511508075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P07AtanValue.lo))) = q11EdgeS000G001082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P07.g.hi = N3.frac (-263755754037) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1055023016148 : Int) * 274877906944 = (-263755754037 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P07AtanValue.hi))) = q11EdgeS000G001082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P07.l.lo = N3.frac (272626880139) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272626880139 : Int) * 1099511627776 = (272626880139 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.lo) = q11EdgeS000G001082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P07.l.hi = N3.frac (545253760281) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545253760281 : Int) * 2199023255552 = (545253760281 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P07LogValue.hi) = q11EdgeS000G001082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P07.a.lo = N3.frac (1724848183681) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724848183681 : Int) * 1099511627776 = (1724848183681 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P07AtanValue.lo = q11EdgeS000G001082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P07.a.hi = N3.frac (1724848183683) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724848183683 : Int) * 1099511627776 = (1724848183683 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P07AtanValue.hi = q11EdgeS000G001082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P07_exact : edge (q11EdgeS000G001082X - pinnedEdge 7) q11EdgeS000G001082Y = q11EdgeS000G001082P07 := by
  rw [q11EdgeS000G001082P07U_exact]
  exact q11EdgeS000G001082P07AtU_exact

end Li2Lean.P0.Q11Data
end
