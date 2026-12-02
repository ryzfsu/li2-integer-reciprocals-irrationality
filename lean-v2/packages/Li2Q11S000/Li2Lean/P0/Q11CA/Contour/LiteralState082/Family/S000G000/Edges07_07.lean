/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G000.Coordinates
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
def q11EdgeS000G000082P07U : Rat := ((32034995311458929003 : Rat) / 25000003676710375625)
def q11EdgeS000G000082P07LogArgument : Rat := ((1026241406631117584016146925695794574009 : Rat) / 625000183835532299449186228528594140625)
def q11EdgeS000G000082P07AtanArgument : Rat := ((32034995311458929003 : Rat) / 21955088750000000)
theorem q11EdgeS000G000082P07U_exact : q11EdgeS000G000082X - pinnedEdge 7 = q11EdgeS000G000082P07U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25000003676710375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (36 : Int) * 200000029413683005000) * (25000003676710375625 : Int) = (32034995311458929003 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 7) = N3.frac (32034995311458929003) (25000003676710375625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P07U = N3.frac (32034995311458929003) (25000003676710375625) := rfl
  have hInt9 : (25000003676710375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25000003676710375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32034995311458929003 : Int) * 25000003676710375625 = (32034995311458929003 : Int) * 25000003676710375625 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 7) = q11EdgeS000G000082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P07LogArgument_exact : q11EdgeS000G000082P07U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P07LogArgument := by
  have hBridge1 : q11EdgeS000G000082P07U = N3.frac (32034995311458929003) (25000003676710375625) := rfl
  have hInt2 : (25000003676710375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25000003676710375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (625000183835532299449186228528594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32034995311458929003 : Int) * (32034995311458929003 : Int) * (625000183835532299449186228528594140625 : Int) = (1026240924605195563639584425695794574009 : Int) * 25000003676710375625 * 25000003676710375625 := rfl
  have hBridge6 : (q11EdgeS000G000082P07U * q11EdgeS000G000082P07U) = N3.frac (1026240924605195563639584425695794574009) (625000183835532299449186228528594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07U ^ 2) = (q11EdgeS000G000082P07U * q11EdgeS000G000082P07U) := pow_two q11EdgeS000G000082P07U
  have hBridge8 : (q11EdgeS000G000082P07U ^ 2) = N3.frac (1026240924605195563639584425695794574009) (625000183835532299449186228528594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt10 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35128142000000 : Int) * (35128142000000 : Int) * (1600000470618962686589916745033201 : Int) = (1233986360372164000000000000 : Int) * 40000005882736601 * 40000005882736601 := rfl
  have hBridge14 : (q11EdgeS000G000082Y * q11EdgeS000G000082Y) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G000082Y ^ 2) = (q11EdgeS000G000082Y * q11EdgeS000G000082Y) := pow_two q11EdgeS000G000082Y
  have hBridge16 : (q11EdgeS000G000082Y ^ 2) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := hBridge15.trans hBridge14
  have hInt17 : (625000183835532299449186228528594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625000183835532299449186228528594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1026240924605195563639584425695794574009 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 625000183835532299449186228528594140625) * (625000183835532299449186228528594140625 : Int) = (1026241406631117584016146925695794574009 : Int) * 625000183835532299449186228528594140625 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P07U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (1026241406631117584016146925695794574009) (625000183835532299449186228528594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P07LogArgument = N3.frac (1026241406631117584016146925695794574009) (625000183835532299449186228528594140625) := rfl
  have hInt23 : (625000183835532299449186228528594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625000183835532299449186228528594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1026241406631117584016146925695794574009 : Int) * 625000183835532299449186228528594140625 = (1026241406631117584016146925695794574009 : Int) * 625000183835532299449186228528594140625 := rfl
  have hBridge26 : ((q11EdgeS000G000082P07U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P07AtanArgument_exact : q11EdgeS000G000082P07U / q11EdgeS000G000082Y = q11EdgeS000G000082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P07U = N3.frac (32034995311458929003) (25000003676710375625) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (25000003676710375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21955088750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32034995311458929003 : Int) * 40000005882736601 * (21955088750000000 : Int) = (32034995311458929003 : Int) * 25000003676710375625 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P07U / q11EdgeS000G000082Y) = N3.frac (32034995311458929003) (21955088750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P07AtanArgument = N3.frac (32034995311458929003) (21955088750000000) := rfl
  have hInt10 : (21955088750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21955088750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32034995311458929003 : Int) * 21955088750000000 = (32034995311458929003 : Int) * 21955088750000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P07U / q11EdgeS000G000082Y) = q11EdgeS000G000082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P07LogK : Int := 1
def q11EdgeS000G000082P07LogDown : Rat := ((451345611041 : Rat) / 549755813888)
def q11EdgeS000G000082P07LogUp : Rat := ((902691222083 : Rat) / 1099511627776)
def q11EdgeS000G000082P07LogY : Rat := ((-98410202847 : Rat) / 1001101424929)
theorem q11EdgeS000G000082P07LogK_exact : logRed q11EdgeS000G000082P07LogArgument = q11EdgeS000G000082P07LogK := by
  have hBridge1 : q11EdgeS000G000082P07LogArgument = N3.frac (1026241406631117584016146925695794574009) (625000183835532299449186228528594140625) := rfl
  have hInt2 : (625000183835532299449186228528594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (272793696371413605256307527029605197389 : Int) * 1026241406631117584016146925695794574009 + (-447923366944113445635081050930155090532 : Int) * 625000183835532299449186228528594140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P07LogArgument.num = (1026241406631117584016146925695794574009 : Int) ∧ q11EdgeS000G000082P07LogArgument.den = (625000183835532299449186228528594140625 : Nat) := N3.canonical hInt2 (272793696371413605256307527029605197389) (-447923366944113445635081050930155090532) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1026241406631117584016146925695794574009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1026241406631117584016146925695794574009 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1026241406631117584016146925695794574009 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 625000183835532299449186228528594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (625000183835532299449186228528594140625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 625000183835532299449186228528594140625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (625000183835532299449186228528594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1250000367671064598898372457057188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1026241406631117584016146925695794574009 : Int) * 1 * (1250000367671064598898372457057188281250 : Int) = (1026241406631117584016146925695794574009 : Int) * 625000183835532299449186228528594140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P07LogArgument / pow2z (1 : Int)) = N3.frac (1026241406631117584016146925695794574009) (1250000367671064598898372457057188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1250000367671064598898372457057188281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250000367671064598898372457057188281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1026241406631117584016146925695794574009 : Int) * 3 ≤ (4 : Int) * 1250000367671064598898372457057188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1921277250790905643545049051141369402973 rfl
  have hBridge42 : (q11EdgeS000G000082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1250000367671064598898372457057188281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250000367671064598898372457057188281249 rfl
  have hInt45 : (2 : Int) * 1250000367671064598898372457057188281250 ≤ (1026241406631117584016146925695794574009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 578723484551223554251695862973007159527 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1026241406631117584016146925695794574009 : Int) - (Nat.log2 625000183835532299449186228528594140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G000082P07LogDown_exact : rdn (q11EdgeS000G000082P07LogArgument / pow2z q11EdgeS000G000082P07LogK) = q11EdgeS000G000082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogArgument = N3.frac (1026241406631117584016146925695794574009) (625000183835532299449186228528594140625) := rfl
  have hInt10 : (625000183835532299449186228528594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1250000367671064598898372457057188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1026241406631117584016146925695794574009 : Int) * 1 * (1250000367671064598898372457057188281250 : Int) = (1026241406631117584016146925695794574009 : Int) * 625000183835532299449186228528594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P07LogArgument / pow2z q11EdgeS000G000082P07LogK) = N3.frac (1026241406631117584016146925695794574009) (1250000367671064598898372457057188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1250000367671064598898372457057188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902691222082 : Int) * 1250000367671064598898372457057188281250 ≤ (1026241406631117584016146925695794574009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169388206111161557598858502012465511484 rfl
  have hInt18 : (1026241406631117584016146925695794574009 : Int) * 1099511627776 < ((902691222082 : Int)+1) * 1250000367671064598898372457057188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080612161559903041299513955044722769765 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P07LogArgument / pow2z q11EdgeS000G000082P07LogK)) = N3.frac (902691222082) 1099511627776 := root129_rdn_cert (902691222082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P07LogDown = N3.frac (451345611041) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902691222082 : Int) * 549755813888 = (451345611041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P07LogArgument / pow2z q11EdgeS000G000082P07LogK)) = q11EdgeS000G000082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P07LogUp_exact : rup (q11EdgeS000G000082P07LogArgument / pow2z q11EdgeS000G000082P07LogK) = q11EdgeS000G000082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogArgument = N3.frac (1026241406631117584016146925695794574009) (625000183835532299449186228528594140625) := rfl
  have hInt10 : (625000183835532299449186228528594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1250000367671064598898372457057188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1026241406631117584016146925695794574009 : Int) * 1 * (1250000367671064598898372457057188281250 : Int) = (1026241406631117584016146925695794574009 : Int) * 625000183835532299449186228528594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P07LogArgument / pow2z q11EdgeS000G000082P07LogK) = N3.frac (1026241406631117584016146925695794574009) (1250000367671064598898372457057188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1250000367671064598898372457057188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902691222083 : Int)-1) * 1250000367671064598898372457057188281250 < (1026241406631117584016146925695794574009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169388206111161557598858502012465511483 rfl
  have hInt18 : (1026241406631117584016146925695794574009 : Int) * 1099511627776 ≤ (902691222083 : Int) * 1250000367671064598898372457057188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1080612161559903041299513955044722769766 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P07LogArgument / pow2z q11EdgeS000G000082P07LogK)) = N3.frac (902691222083) 1099511627776 := root129_rup_cert (902691222083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P07LogUp = N3.frac (902691222083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902691222083 : Int) * 1099511627776 = (902691222083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P07LogArgument / pow2z q11EdgeS000G000082P07LogK)) = q11EdgeS000G000082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P07LogY_exact : logCoordinate q11EdgeS000G000082P07LogDown = q11EdgeS000G000082P07LogY := by
  have hBridge1 : q11EdgeS000G000082P07LogDown = N3.frac (451345611041) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451345611041 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98410202847 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P07LogDown - (1 : Rat)) = N3.frac (-98410202847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451345611041 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1001101424929 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P07LogDown + (1 : Rat)) = N3.frac (1001101424929) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98410202847 : Int) * 549755813888 * (1001101424929 : Int) = (-98410202847 : Int) * 549755813888 * (1001101424929 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P07LogDown - (1 : Rat)) / (q11EdgeS000G000082P07LogDown + (1 : Rat))) = N3.frac (-98410202847) (1001101424929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P07LogDown = ((q11EdgeS000G000082P07LogDown - (1 : Rat)) / (q11EdgeS000G000082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P07LogDown = N3.frac (-98410202847) (1001101424929) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt23 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98410202847 : Int) * 1001101424929 = (-98410202847 : Int) * 1001101424929 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P07LogDown = q11EdgeS000G000082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P07LogH0 : Rat := ((35502066565077181939371933134842092843243732818741591848195176890737128300256115024385427870567808041211185732686235607972 : Rat) / 35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035)
def q11EdgeS000G000082P07LogH1 : Rat := ((35515737907245229432090951411117271605307667770520580627723471516523879531108844673334896970024579 : Rat) / 105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905)
def q11EdgeS000G000082P07LogH2 : Rat := ((7095392379205791794209268180345259478630451590754772895812964172607299872 : Rat) / 35231937068047387314985867540078052781490988912077127806836569847348187235)
def q11EdgeS000G000082P07LogH3 : Rat := ((1012021712747744408470380889129579957846200460165 : Rat) / 7030890887184036734664066241995892664546978981767)
def q11EdgeS000G000082P07LogH4 : Rat := ((1010127800469373239214012 : Rat) / 9019836566953868003895369)
def q11EdgeS000G000082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P07LogP1 : Rat := ((9684568024387686905409 : Rat) / 1002204062994874222655041)
def q11EdgeS000G000082P07LogP2 : Rat := ((93790857818992424991045329220257606913457281 : Rat) / 1004412983883433819237723748856556094935282711681)
def q11EdgeS000G000082P07LogP3 : Rat := ((908323942613705906389996766012250591178274993440652961348209332929 : Rat) / 1006626773372782494713881929716515793756885397487917937338187709924233921)
def q11EdgeS000G000082P07LogP4 : Rat := ((8796725010422452503585309699543215352489025786031493638391592555423962627062776211912961 : Rat) / 1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761)
def q11EdgeS000G000082P07LogP5 : Rat := ((85192481755268725344905669555220544003709888679180198679946389600377462815358717931450147636531899450148106049 : Rat) / 1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201)
def q11EdgeS000G000082P07LogP6 : Rat := ((825052384725306900618324643280965627939096323420287944427219068391359917322064654505750913861929633203850757321247045076859163719041 : Rat) / 1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241)
theorem q11EdgeS000G000082P07LogH6_exact : hsum (q11EdgeS000G000082P07LogY ^ 2) 6 0 = q11EdgeS000G000082P07LogH6 := by
  have hBridge1 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt2 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge6 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge8 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P07LogH5_exact : hsum (q11EdgeS000G000082P07LogY ^ 2) 5 1 = q11EdgeS000G000082P07LogH5 := by
  have hBridge1 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt2 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge6 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge8 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9684568024387686905409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1002204062994874222655041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH6)) = q11EdgeS000G000082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 5 0 q11EdgeS000G000082P07LogH6 q11EdgeS000G000082P07LogH5 q11EdgeS000G000082P07LogH6_exact hBridge32
theorem q11EdgeS000G000082P07LogH4_exact : hsum (q11EdgeS000G000082P07LogY ^ 2) 4 2 = q11EdgeS000G000082P07LogH4 := by
  have hBridge1 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt2 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge6 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge8 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogH4 = N3.frac (1010127800469373239214012) (9019836566953868003895369) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9684568024387686905409 : Int) * (1 : Int) * (1002204062994874222655041 : Int) = (880415274944335173219 : Int) * 1002204062994874222655041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH5) = N3.frac (880415274944335173219) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9019836566953868003895369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1002204062994874222655041 + (880415274944335173219 : Int) * 9) * (9019836566953868003895369 : Int) = (1010127800469373239214012 : Int) * 9 * 1002204062994874222655041 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH5)) = N3.frac (1010127800469373239214012) (9019836566953868003895369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9019836566953868003895369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9019836566953868003895369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1010127800469373239214012 : Int) * 9019836566953868003895369 = (1010127800469373239214012 : Int) * 9019836566953868003895369 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH5)) = q11EdgeS000G000082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 4 1 q11EdgeS000G000082P07LogH5 q11EdgeS000G000082P07LogH4 q11EdgeS000G000082P07LogH5_exact hBridge32
theorem q11EdgeS000G000082P07LogH3_exact : hsum (q11EdgeS000G000082P07LogY ^ 2) 3 3 = q11EdgeS000G000082P07LogH3 := by
  have hBridge1 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt2 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge6 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge8 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogH3 = N3.frac (1012021712747744408470380889129579957846200460165) (7030890887184036734664066241995892664546978981767) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P07LogH4 = N3.frac (1010127800469373239214012) (9019836566953868003895369) := rfl
  have hInt19 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9019836566953868003895369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1004412983883433819237723748856556094935282711681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9684568024387686905409 : Int) * (1010127800469373239214012 : Int) * (1004412983883433819237723748856556094935282711681 : Int) = (1086961266330084176093877181860551844416821212 : Int) * 1002204062994874222655041 * 9019836566953868003895369 := rfl
  have hBridge23 : ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH4) = N3.frac (1086961266330084176093877181860551844416821212) (1004412983883433819237723748856556094935282711681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1004412983883433819237723748856556094935282711681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7030890887184036734664066241995892664546978981767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1004412983883433819237723748856556094935282711681 + (1086961266330084176093877181860551844416821212 : Int) * 7) * (7030890887184036734664066241995892664546978981767 : Int) = (1012021712747744408470380889129579957846200460165 : Int) * 7 * 1004412983883433819237723748856556094935282711681 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH4)) = N3.frac (1012021712747744408470380889129579957846200460165) (7030890887184036734664066241995892664546978981767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7030890887184036734664066241995892664546978981767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7030890887184036734664066241995892664546978981767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1012021712747744408470380889129579957846200460165 : Int) * 7030890887184036734664066241995892664546978981767 = (1012021712747744408470380889129579957846200460165 : Int) * 7030890887184036734664066241995892664546978981767 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH4)) = q11EdgeS000G000082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 3 2 q11EdgeS000G000082P07LogH4 q11EdgeS000G000082P07LogH3 q11EdgeS000G000082P07LogH4_exact hBridge32
theorem q11EdgeS000G000082P07LogH2_exact : hsum (q11EdgeS000G000082P07LogY ^ 2) 2 4 = q11EdgeS000G000082P07LogH2 := by
  have hBridge1 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt2 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge6 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge8 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogH2 = N3.frac (7095392379205791794209268180345259478630451590754772895812964172607299872) (35231937068047387314985867540078052781490988912077127806836569847348187235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P07LogH3 = N3.frac (1012021712747744408470380889129579957846200460165) (7030890887184036734664066241995892664546978981767) := rfl
  have hInt19 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7030890887184036734664066241995892664546978981767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7046387413609477462997173508015610556298197782415425561367313969469637447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9684568024387686905409 : Int) * (1012021712747744408470380889129579957846200460165 : Int) * (7046387413609477462997173508015610556298197782415425561367313969469637447 : Int) = (9800993119262866242418934465929784466450761667869466889130040627532485 : Int) * 1002204062994874222655041 * 7030890887184036734664066241995892664546978981767 := rfl
  have hBridge23 : ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH3) = N3.frac (9800993119262866242418934465929784466450761667869466889130040627532485) (7046387413609477462997173508015610556298197782415425561367313969469637447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7046387413609477462997173508015610556298197782415425561367313969469637447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35231937068047387314985867540078052781490988912077127806836569847348187235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7046387413609477462997173508015610556298197782415425561367313969469637447 + (9800993119262866242418934465929784466450761667869466889130040627532485 : Int) * 5) * (35231937068047387314985867540078052781490988912077127806836569847348187235 : Int) = (7095392379205791794209268180345259478630451590754772895812964172607299872 : Int) * 5 * 7046387413609477462997173508015610556298197782415425561367313969469637447 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH3)) = N3.frac (7095392379205791794209268180345259478630451590754772895812964172607299872) (35231937068047387314985867540078052781490988912077127806836569847348187235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35231937068047387314985867540078052781490988912077127806836569847348187235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35231937068047387314985867540078052781490988912077127806836569847348187235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7095392379205791794209268180345259478630451590754772895812964172607299872 : Int) * 35231937068047387314985867540078052781490988912077127806836569847348187235 = (7095392379205791794209268180345259478630451590754772895812964172607299872 : Int) * 35231937068047387314985867540078052781490988912077127806836569847348187235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH3)) = q11EdgeS000G000082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 2 3 q11EdgeS000G000082P07LogH3 q11EdgeS000G000082P07LogH2 q11EdgeS000G000082P07LogH3_exact hBridge32
theorem q11EdgeS000G000082P07LogH1_exact : hsum (q11EdgeS000G000082P07LogY ^ 2) 1 5 = q11EdgeS000G000082P07LogH1 := by
  have hBridge1 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt2 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge6 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge8 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogH1 = N3.frac (35515737907245229432090951411117271605307667770520580627723471516523879531108844673334896970024579) (105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P07LogH2 = N3.frac (7095392379205791794209268180345259478630451590754772895812964172607299872) (35231937068047387314985867540078052781490988912077127806836569847348187235) := rfl
  have hInt19 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35231937068047387314985867540078052781490988912077127806836569847348187235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35309590476776807978771078724380234838786531743661709711258759469936085759000768657907760084601635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9684568024387686905409 : Int) * (7095392379205791794209268180345259478630451590754772895812964172607299872 : Int) * (35309590476776807978771078724380234838786531743661709711258759469936085759000768657907760084601635 : Int) = (68715810156140484439957562245678922173712008952956972154904015529264590702692005142378961807648 : Int) * 1002204062994874222655041 * 35231937068047387314985867540078052781490988912077127806836569847348187235 := rfl
  have hBridge23 : ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH2) = N3.frac (68715810156140484439957562245678922173712008952956972154904015529264590702692005142378961807648) (35309590476776807978771078724380234838786531743661709711258759469936085759000768657907760084601635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35309590476776807978771078724380234838786531743661709711258759469936085759000768657907760084601635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35309590476776807978771078724380234838786531743661709711258759469936085759000768657907760084601635 + (68715810156140484439957562245678922173712008952956972154904015529264590702692005142378961807648 : Int) * 3) * (105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905 : Int) = (35515737907245229432090951411117271605307667770520580627723471516523879531108844673334896970024579 : Int) * 3 * 35309590476776807978771078724380234838786531743661709711258759469936085759000768657907760084601635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH2)) = N3.frac (35515737907245229432090951411117271605307667770520580627723471516523879531108844673334896970024579) (105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35515737907245229432090951411117271605307667770520580627723471516523879531108844673334896970024579 : Int) * 105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905 = (35515737907245229432090951411117271605307667770520580627723471516523879531108844673334896970024579 : Int) * 105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH2)) = q11EdgeS000G000082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 1 4 q11EdgeS000G000082P07LogH2 q11EdgeS000G000082P07LogH1 q11EdgeS000G000082P07LogH2_exact hBridge32
theorem q11EdgeS000G000082P07LogH0_exact : hsum (q11EdgeS000G000082P07LogY ^ 2) 0 6 = q11EdgeS000G000082P07LogH0 := by
  have hBridge1 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt2 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge6 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge8 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P07LogH0 = N3.frac (35502066565077181939371933134842092843243732818741591848195176890737128300256115024385427870567808041211185732686235607972) (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P07LogH1 = N3.frac (35515737907245229432090951411117271605307667770520580627723471516523879531108844673334896970024579) (105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905) := rfl
  have hInt19 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9684568024387686905409 : Int) * (35515737907245229432090951411117271605307667770520580627723471516523879531108844673334896970024579 : Int) * (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 : Int) = (114651526566346937802382908124816518057230808240084020119485596807903312894746843150409524858996327994552858555726015937 : Int) * 1002204062994874222655041 * 105928771430330423936313236173140704516359595230985129133776278409808257277002305973723280253804905 := rfl
  have hBridge23 : ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH1) = N3.frac (114651526566346937802382908124816518057230808240084020119485596807903312894746843150409524858996327994552858555726015937) (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 + (114651526566346937802382908124816518057230808240084020119485596807903312894746843150409524858996327994552858555726015937 : Int) * 1) * (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 : Int) = (35502066565077181939371933134842092843243732818741591848195176890737128300256115024385427870567808041211185732686235607972 : Int) * 1 * 35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH1)) = N3.frac (35502066565077181939371933134842092843243732818741591848195176890737128300256115024385427870567808041211185732686235607972) (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35502066565077181939371933134842092843243732818741591848195176890737128300256115024385427870567808041211185732686235607972 : Int) * 35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 = (35502066565077181939371933134842092843243732818741591848195176890737128300256115024385427870567808041211185732686235607972 : Int) * 35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P07LogY ^ 2) * q11EdgeS000G000082P07LogH1)) = q11EdgeS000G000082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 0 5 q11EdgeS000G000082P07LogH1 q11EdgeS000G000082P07LogH0 q11EdgeS000G000082P07LogH1_exact hBridge32
theorem q11EdgeS000G000082P07LogP0_exact : (q11EdgeS000G000082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P07LogP0 := by
  have hBridge1 : q11EdgeS000G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P07LogP1_exact : (q11EdgeS000G000082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P07LogP1 := by
  have hBridge1 : q11EdgeS000G000082P07LogP1 = N3.frac (9684568024387686905409) (1002204062994874222655041) := rfl
  have hBridge2 : q11EdgeS000G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt4 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge8 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge10 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9684568024387686905409 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1 * 1002204062994874222655041 := rfl
  have hBridge15 : (q11EdgeS000G000082P07LogP0 * (q11EdgeS000G000082P07LogY ^ 2)) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9684568024387686905409 : Int) * 1002204062994874222655041 = (9684568024387686905409 : Int) * 1002204062994874222655041 := rfl
  have hBridge19 : (q11EdgeS000G000082P07LogP0 * (q11EdgeS000G000082P07LogY ^ 2)) = q11EdgeS000G000082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 0 q11EdgeS000G000082P07LogP0 q11EdgeS000G000082P07LogP1 q11EdgeS000G000082P07LogP0_exact hBridge19
theorem q11EdgeS000G000082P07LogP2_exact : (q11EdgeS000G000082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P07LogP2 := by
  have hBridge1 : q11EdgeS000G000082P07LogP2 = N3.frac (93790857818992424991045329220257606913457281) (1004412983883433819237723748856556094935282711681) := rfl
  have hBridge2 : q11EdgeS000G000082P07LogP1 = N3.frac (9684568024387686905409) (1002204062994874222655041) := rfl
  have hBridge3 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt4 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge8 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge10 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge9.trans hBridge8
  have hInt11 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004412983883433819237723748856556094935282711681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9684568024387686905409 : Int) * (9684568024387686905409 : Int) * (1004412983883433819237723748856556094935282711681 : Int) = (93790857818992424991045329220257606913457281 : Int) * 1002204062994874222655041 * 1002204062994874222655041 := rfl
  have hBridge15 : (q11EdgeS000G000082P07LogP1 * (q11EdgeS000G000082P07LogY ^ 2)) = N3.frac (93790857818992424991045329220257606913457281) (1004412983883433819237723748856556094935282711681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004412983883433819237723748856556094935282711681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004412983883433819237723748856556094935282711681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93790857818992424991045329220257606913457281 : Int) * 1004412983883433819237723748856556094935282711681 = (93790857818992424991045329220257606913457281 : Int) * 1004412983883433819237723748856556094935282711681 := rfl
  have hBridge19 : (q11EdgeS000G000082P07LogP1 * (q11EdgeS000G000082P07LogY ^ 2)) = q11EdgeS000G000082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 1 q11EdgeS000G000082P07LogP1 q11EdgeS000G000082P07LogP2 q11EdgeS000G000082P07LogP1_exact hBridge19
theorem q11EdgeS000G000082P07LogP3_exact : (q11EdgeS000G000082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P07LogP3 := by
  have hBridge1 : q11EdgeS000G000082P07LogP3 = N3.frac (908323942613705906389996766012250591178274993440652961348209332929) (1006626773372782494713881929716515793756885397487917937338187709924233921) := rfl
  have hBridge2 : q11EdgeS000G000082P07LogP2 = N3.frac (93790857818992424991045329220257606913457281) (1004412983883433819237723748856556094935282711681) := rfl
  have hBridge3 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt4 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge8 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge10 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge9.trans hBridge8
  have hInt11 : (1004412983883433819237723748856556094935282711681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006626773372782494713881929716515793756885397487917937338187709924233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93790857818992424991045329220257606913457281 : Int) * (9684568024387686905409 : Int) * (1006626773372782494713881929716515793756885397487917937338187709924233921 : Int) = (908323942613705906389996766012250591178274993440652961348209332929 : Int) * 1004412983883433819237723748856556094935282711681 * 1002204062994874222655041 := rfl
  have hBridge15 : (q11EdgeS000G000082P07LogP2 * (q11EdgeS000G000082P07LogY ^ 2)) = N3.frac (908323942613705906389996766012250591178274993440652961348209332929) (1006626773372782494713881929716515793756885397487917937338187709924233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006626773372782494713881929716515793756885397487917937338187709924233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006626773372782494713881929716515793756885397487917937338187709924233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (908323942613705906389996766012250591178274993440652961348209332929 : Int) * 1006626773372782494713881929716515793756885397487917937338187709924233921 = (908323942613705906389996766012250591178274993440652961348209332929 : Int) * 1006626773372782494713881929716515793756885397487917937338187709924233921 := rfl
  have hBridge19 : (q11EdgeS000G000082P07LogP2 * (q11EdgeS000G000082P07LogY ^ 2)) = q11EdgeS000G000082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 2 q11EdgeS000G000082P07LogP2 q11EdgeS000G000082P07LogP3 q11EdgeS000G000082P07LogP2_exact hBridge19
theorem q11EdgeS000G000082P07LogP4_exact : (q11EdgeS000G000082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P07LogP4 := by
  have hBridge1 : q11EdgeS000G000082P07LogP4 = N3.frac (8796725010422452503585309699543215352489025786031493638391592555423962627062776211912961) (1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761) := rfl
  have hBridge2 : q11EdgeS000G000082P07LogP3 = N3.frac (908323942613705906389996766012250591178274993440652961348209332929) (1006626773372782494713881929716515793756885397487917937338187709924233921) := rfl
  have hBridge3 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt4 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge8 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge10 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge9.trans hBridge8
  have hInt11 : (1006626773372782494713881929716515793756885397487917937338187709924233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908323942613705906389996766012250591178274993440652961348209332929 : Int) * (9684568024387686905409 : Int) * (1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761 : Int) = (8796725010422452503585309699543215352489025786031493638391592555423962627062776211912961 : Int) * 1006626773372782494713881929716515793756885397487917937338187709924233921 * 1002204062994874222655041 := rfl
  have hBridge15 : (q11EdgeS000G000082P07LogP3 * (q11EdgeS000G000082P07LogY ^ 2)) = N3.frac (8796725010422452503585309699543215352489025786031493638391592555423962627062776211912961) (1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8796725010422452503585309699543215352489025786031493638391592555423962627062776211912961 : Int) * 1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761 = (8796725010422452503585309699543215352489025786031493638391592555423962627062776211912961 : Int) * 1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761 := rfl
  have hBridge19 : (q11EdgeS000G000082P07LogP3 * (q11EdgeS000G000082P07LogY ^ 2)) = q11EdgeS000G000082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 3 q11EdgeS000G000082P07LogP3 q11EdgeS000G000082P07LogP4 q11EdgeS000G000082P07LogP3_exact hBridge19
theorem q11EdgeS000G000082P07LogP5_exact : (q11EdgeS000G000082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P07LogP5 := by
  have hBridge1 : q11EdgeS000G000082P07LogP5 = N3.frac (85192481755268725344905669555220544003709888679180198679946389600377462815358717931450147636531899450148106049) (1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201) := rfl
  have hBridge2 : q11EdgeS000G000082P07LogP4 = N3.frac (8796725010422452503585309699543215352489025786031493638391592555423962627062776211912961) (1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761) := rfl
  have hBridge3 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt4 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge8 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge10 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge9.trans hBridge8
  have hInt11 : (1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8796725010422452503585309699543215352489025786031493638391592555423962627062776211912961 : Int) * (9684568024387686905409 : Int) * (1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201 : Int) = (85192481755268725344905669555220544003709888679180198679946389600377462815358717931450147636531899450148106049 : Int) * 1008845442193623085107745106410863852536758049818905991750250270569602450257164818797364573845761 * 1002204062994874222655041 := rfl
  have hBridge15 : (q11EdgeS000G000082P07LogP4 * (q11EdgeS000G000082P07LogY ^ 2)) = N3.frac (85192481755268725344905669555220544003709888679180198679946389600377462815358717931450147636531899450148106049) (1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85192481755268725344905669555220544003709888679180198679946389600377462815358717931450147636531899450148106049 : Int) * 1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201 = (85192481755268725344905669555220544003709888679180198679946389600377462815358717931450147636531899450148106049 : Int) * 1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201 := rfl
  have hBridge19 : (q11EdgeS000G000082P07LogP4 * (q11EdgeS000G000082P07LogY ^ 2)) = q11EdgeS000G000082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 4 q11EdgeS000G000082P07LogP4 q11EdgeS000G000082P07LogP5 q11EdgeS000G000082P07LogP4_exact hBridge19
theorem q11EdgeS000G000082P07LogP6_exact : (q11EdgeS000G000082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P07LogP6 := by
  have hBridge1 : q11EdgeS000G000082P07LogP6 = N3.frac (825052384725306900618324643280965627939096323420287944427219068391359917322064654505750913861929633203850757321247045076859163719041) (1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241) := rfl
  have hBridge2 : q11EdgeS000G000082P07LogP5 = N3.frac (85192481755268725344905669555220544003709888679180198679946389600377462815358717931450147636531899450148106049) (1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201) := rfl
  have hBridge3 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hInt4 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge8 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge10 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge9.trans hBridge8
  have hInt11 : (1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85192481755268725344905669555220544003709888679180198679946389600377462815358717931450147636531899450148106049 : Int) * (9684568024387686905409 : Int) * (1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241 : Int) = (825052384725306900618324643280965627939096323420287944427219068391359917322064654505750913861929633203850757321247045076859163719041 : Int) * 1011069001100309571473415720763350752148185771728614509373591179826549285353181948035286238448823191806189510689443131201 * 1002204062994874222655041 := rfl
  have hBridge15 : (q11EdgeS000G000082P07LogP5 * (q11EdgeS000G000082P07LogY ^ 2)) = N3.frac (825052384725306900618324643280965627939096323420287944427219068391359917322064654505750913861929633203850757321247045076859163719041) (1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825052384725306900618324643280965627939096323420287944427219068391359917322064654505750913861929633203850757321247045076859163719041 : Int) * 1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241 = (825052384725306900618324643280965627939096323420287944427219068391359917322064654505750913861929633203850757321247045076859163719041 : Int) * 1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241 := rfl
  have hBridge19 : (q11EdgeS000G000082P07LogP5 * (q11EdgeS000G000082P07LogY ^ 2)) = q11EdgeS000G000082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07LogY ^ 2) 5 q11EdgeS000G000082P07LogP5 q11EdgeS000G000082P07LogP6 q11EdgeS000G000082P07LogP5_exact hBridge19
def q11EdgeS000G000082P07LogPositive : QI := ⟨((136313697685 : Rat) / 274877906944), ((545254790743 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P07LogPositive_exact : logPos q11EdgeS000G000082P07LogArgument q11EdgeS000G000082P07LogK = q11EdgeS000G000082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P07LogArgument q11EdgeS000G000082P07LogK q11EdgeS000G000082P07LogDown q11EdgeS000G000082P07LogUp q11EdgeS000G000082P07LogY q11EdgeS000G000082P07LogH0 q11EdgeS000G000082P07LogP6 q11EdgeS000G000082P07LogPositive
    q11EdgeS000G000082P07LogDown_exact q11EdgeS000G000082P07LogUp_exact q11EdgeS000G000082P07LogY_exact q11EdgeS000G000082P07LogH0_exact q11EdgeS000G000082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P07LogDown = N3.frac (451345611041) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G000082P07LogUp = N3.frac (902691222083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P07LogY = N3.frac (-98410202847) (1001101424929) := rfl
  have hBridge7 : q11EdgeS000G000082P07LogH0 = N3.frac (35502066565077181939371933134842092843243732818741591848195176890737128300256115024385427870567808041211185732686235607972) (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035) := rfl
  have hBridge8 : q11EdgeS000G000082P07LogP6 = N3.frac (825052384725306900618324643280965627939096323420287944427219068391359917322064654505750913861929633203850757321247045076859163719041) (1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451345611041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451345611040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1001101424929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001101424928 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98410202847 : Int) * 1 < (0 : Int) * 1001101424929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98410202846 rfl
  have hBridge16 : q11EdgeS000G000082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082P07LogY) = N3.frac (98410202847) (1001101424929) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98410202847) (1001101424929))
  have hInt18 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98410202847 : Int) * (35502066565077181939371933134842092843243732818741591848195176890737128300256115024385427870567808041211185732686235607972 : Int) * (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 : Int) = (-3493765572156942000864716795578330960017622720153831137056568988664487551382468601601934308253465250403750523519044764385358890296284 : Int) * 1001101424929 * 35387415038510835001569550226717276325186502010501507828075691293929224987361368181235018345708811713216632874130509592035 := rfl
  have hBridge22 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0) = N3.frac (-3493765572156942000864716795578330960017622720153831137056568988664487551382468601601934308253465250403750523519044764385358890296284) (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3493765572156942000864716795578330960017622720153831137056568988664487551382468601601934308253465250403750523519044764385358890296284 : Int) * (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 : Int) = (-6987531144313884001729433591156661920035245440307662274113137977328975102764937203203868616506930500807501047038089528770717780592568 : Int) * 1 * 35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) = N3.frac (-6987531144313884001729433591156661920035245440307662274113137977328975102764937203203868616506930500807501047038089528770717780592568) (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1014413531954794818947313376903347783720043815890859961702366883369721877423995435039979078019749196723806686455175230727773370079690068718412440059273993889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98410202847 : Int) * (825052384725306900618324643280965627939096323420287944427219068391359917322064654505750913861929633203850757321247045076859163719041 : Int) * (1014413531954794818947313376903347783720043815890859961702366883369721877423995435039979078019749196723806686455175230727773370079690068718412440059273993889 : Int) = (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727 : Int) * 1001101424929 * 1013297460870899208508415838792203605418192539158109411324224867199386758434742908181202343709194663395029637038247483223279740500362318727034241 := rfl
  have hBridge32 : ((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) = N3.frac (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727) (1014413531954794818947313376903347783720043815890859961702366883369721877423995435039979078019749196723806686455175230727773370079690068718412440059273993889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1001101424929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98410202847 : Int) * (-98410202847 : Int) * (1002204062994874222655041 : Int) = (9684568024387686905409 : Int) * 1001101424929 * 1001101424929 := rfl
  have hBridge37 : (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) = N3.frac (9684568024387686905409) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082P07LogY ^ 2) = (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogY) := pow_two q11EdgeS000G000082P07LogY
  have hBridge39 : (q11EdgeS000G000082P07LogY ^ 2) = N3.frac (9684568024387686905409) (1002204062994874222655041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1002204062994874222655041 - (9684568024387686905409 : Int) * 1) * (1002204062994874222655041 : Int) = (992519494970486535749632 : Int) * 1 * 1002204062994874222655041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2)) = N3.frac (992519494970486535749632) (1002204062994874222655041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1014413531954794818947313376903347783720043815890859961702366883369721877423995435039979078019749196723806686455175230727773370079690068718412440059273993889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1002204062994874222655041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1004610980540546732172166729690746622005685559407201613032690248064907286855104641951173132276730775083942642811950488350259716264839278689425268934839369728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992519494970486535749632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727 : Int) * 1002204062994874222655041 * (1004610980540546732172166729690746622005685559407201613032690248064907286855104641951173132276730775083942642811950488350259716264839278689425268934839369728 : Int) = (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727 : Int) * 1014413531954794818947313376903347783720043815890859961702366883369721877423995435039979078019749196723806686455175230727773370079690068718412440059273993889 * (992519494970486535749632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))) = N3.frac (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727) (1004610980540546732172166729690746622005685559407201613032690248064907286855104641951173132276730775083942642811950488350259716264839278689425268934839369728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1004610980540546732172166729690746622005685559407201613032690248064907286855104641951173132276730775083942642811950488350259716264839278689425268934839369728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727 : Int) * (502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864 : Int) = (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727 : Int) * 1 * 1004610980540546732172166729690746622005685559407201613032690248064907286855104641951173132276730775083942642811950488350259716264839278689425268934839369728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2)))) = N3.frac (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727) (502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G000082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G000082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G000082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902691222083 : Int) * 549755813888 - (451345611041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G000082P07LogUp - q11EdgeS000G000082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902691222082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451345611041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902691222082 : Int) = (1 : Int) * 1099511627776 * (451345611041 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082P07LogUp - q11EdgeS000G000082P07LogDown) / q11EdgeS000G000082P07LogDown) = N3.frac (1) (902691222082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6987531144313884001729433591156661920035245440307662274113137977328975102764937203203868616506930500807501047038089528770717780592568 : Int) * 502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864 - (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727 : Int) * 35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515) * (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) = (-3467630441225322785168425517179271471416032504670768931143365490007483495210066965675787707690625330146544661454667362159736146371851681956360594456944807933 : Int) * 35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 * 502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) = N3.frac (-3467630441225322785168425517179271471416032504670768931143365490007483495210066965675787707690625330146544661454667362159736146371851681956360594456944807933) (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3467630441225322785168425517179271471416032504670768931143365490007483495210066965675787707690625330146544661454667362159736146371851681956360594456944807933 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240) * (1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 : Int) = (831449199809686000769983228773231353569493782588365151349639166109247657454443489457545093610827624710498681810183476251762259874169038850951841130823600817609656223003283 : Int) * 17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) + ((q11EdgeS000G000082P07LogK : Rat) * L2.lo)) = N3.frac (831449199809686000769983228773231353569493782588365151349639166109247657454443489457545093610827624710498681810183476251762259874169038850951841130823600817609656223003283) (1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6987531144313884001729433591156661920035245440307662274113137977328975102764937203203868616506930500807501047038089528770717780592568 : Int) * 502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864 + (81193572540218536464178197870578743059521199749662453446231291748500095445849531678759919961208119354431259529498492049013063007241607726309727 : Int) * 35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515) * (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) = (-3467630441219639235090610219626778997565091992656602447160889118266247304787671958994578240473112135749260093099857173992671251928420767545853681916103127043 : Int) * 35426391619607120330276884683464300335166043934390182808589622506419266902124097702081377984922547738612536872355517854499140968840515 * 502305490270273366086083364845373311002842779703600806516345124032453643427552320975586566138365387541971321405975244175129858132419639344712634467419684864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) = N3.frac (-3467630441219639235090610219626778997565091992656602447160889118266247304787671958994578240473112135749260093099857173992671251928420767545853681916103127043) (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902691222082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3467630441219639235090610219626778997565091992656602447160889118266247304787671958994578240473112135749260093099857173992671251928420767545853681916103127043 : Int) * 902691222082 + (1 : Int) * 17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240) * (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) = (-3467630441200163370332658084690807677457540954970450767490117277643354011149264752414236706704926757243550432475173704900529034242632876739931919744609054723 : Int) * 17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 * 902691222082 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) + ((q11EdgeS000G000082P07LogUp - q11EdgeS000G000082P07LogDown) / q11EdgeS000G000082P07LogDown)) = N3.frac (-3467630441200163370332658084690807677457540954970450767490117277643354011149264752414236706704926757243550432475173704900529034242632876739931919744609054723) (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3467630441200163370332658084690807677457540954970450767490117277643354011149264752414236706704926757243550432475173704900529034242632876739931919744609054723 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240) * (1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 : Int) = (831449199812085389546128031309997726419101676290863227744516381461664221660459485685065738609918096372747270257214158417211031196269481619292735805789501294739110092475757 : Int) * 17580692159459567813012917769588065885099497289626028228072079341135877519964331234145529814842788563968996249209133546129545034634687377064942206359688970240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) + ((q11EdgeS000G000082P07LogUp - q11EdgeS000G000082P07LogDown) / q11EdgeS000G000082P07LogDown)) + ((q11EdgeS000G000082P07LogK : Rat) * L2.hi)) = N3.frac (831449199812085389546128031309997726419101676290863227744516381461664221660459485685065738609918096372747270257214158417211031196269481619292735805789501294739110092475757) (1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545254790740 : Int) * 1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 ≤ (831449199809686000769983228773231353569493782588365151349639166109247657454443489457545093610827624710498681810183476251762259874169038850951841130823600817609656223003283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1615137519914774428797837286875008706128455709731102609175192909212366081149332641565068972440103878408504720180658716203030858185764728317485295521877599130107746721988608 rfl
  have hInt115 : (831449199809686000769983228773231353569493782588365151349639166109247657454443489457545093610827624710498681810183476251762259874169038850951841130823600817609656223003283 : Int) * 1099511627776 < ((545254790740 : Int)+1) * 1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61487937797357816553278680836255511734579233813860104836197713988611007775488376095599383009838573447059039547690353976865022955391218134173163794346400869892253278011391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) + ((q11EdgeS000G000082P07LogK : Rat) * L2.lo))) = N3.frac (545254790740) 1099511627776 := root129_rdn_cert (545254790740 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545254790743 : Int)-1) * 1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 < (831449199812085389546128031309997726419101676290863227744516381461664221660459485685065738609918096372747270257214158417211031196269481619292735805789501294739110092475757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900042463416946253177694050744187118574825277081425980942045668192276927315190237839130798390764946450390502272231677745084527492277618354096047791650483027689468887826431 rfl
  have hInt119 : (831449199812085389546128031309997726419101676290863227744516381461664221660459485685065738609918096372747270257214158417211031196269481619292735805789501294739110092475757 : Int) * 1099511627776 ≤ (545254790743 : Int) * 1676625457712132245351115967711264217863034943544962714011390623200977088924821017660668355449942451855563759728349070179895881141155946451658459316224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 776582994295185992173421916967077099288209666463536733069344955008700161609630779821537557059177505405173257456117392434811353648878328097562411524573516972310531112173568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) + ((q11EdgeS000G000082P07LogUp - q11EdgeS000G000082P07LogDown) / q11EdgeS000G000082P07LogDown)) + ((q11EdgeS000G000082P07LogK : Rat) * L2.hi))) = N3.frac (545254790743) 1099511627776 := root129_rup_cert (545254790743 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082P07LogPositive.lo = N3.frac (136313697685) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G000082P07LogPositive.hi = N3.frac (545254790743) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545254790740 : Int) * 274877906944 = (136313697685 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) + ((q11EdgeS000G000082P07LogK : Rat) * L2.lo))) = q11EdgeS000G000082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545254790743 : Int) * 1099511627776 = (545254790743 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082P07LogY * q11EdgeS000G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P07LogY) * q11EdgeS000G000082P07LogP6) / ((1 : Rat) - (q11EdgeS000G000082P07LogY ^ 2))))) + ((q11EdgeS000G000082P07LogUp - q11EdgeS000G000082P07LogDown) / q11EdgeS000G000082P07LogDown)) + ((q11EdgeS000G000082P07LogK : Rat) * L2.hi))) = q11EdgeS000G000082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082P07LogValue : QI := ⟨((136313697685 : Rat) / 274877906944), ((545254790743 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P07LogValue_exact : logI q11EdgeS000G000082P07LogArgument = q11EdgeS000G000082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P07LogArgument q11EdgeS000G000082P07LogK q11EdgeS000G000082P07LogPositive q11EdgeS000G000082P07LogValue q11EdgeS000G000082P07LogK_exact q11EdgeS000G000082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P07LogArgument = N3.frac (1026241406631117584016146925695794574009) (625000183835532299449186228528594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (625000183835532299449186228528594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625000183835532299449186228528594140624 rfl
  have hInt7 : (0 : Int) * 625000183835532299449186228528594140625 < (1026241406631117584016146925695794574009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1026241406631117584016146925695794574008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P07LogPositive.lo = N3.frac (136313697685) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G000082P07LogPositive.hi = N3.frac (545254790743) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082P07LogValue.lo = N3.frac (136313697685) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G000082P07LogValue.hi = N3.frac (545254790743) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136313697685 : Int) * 274877906944 = (136313697685 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G000082P07LogPositive.lo = q11EdgeS000G000082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545254790743 : Int) * 1099511627776 = (545254790743 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082P07LogPositive.hi = q11EdgeS000G000082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P07AtanMagnitude : Rat := ((32034995311458929003 : Rat) / 21955088750000000)
def q11EdgeS000G000082P07AtanReduced : Rat := ((21955088750000000 : Rat) / 32034995311458929003)
def q11EdgeS000G000082P07AtanRatio : Rat := ((21955088750000000 : Rat) / 32034995311458929003)
def q11EdgeS000G000082P07AtanDown : Rat := ((753547023 : Rat) / 1099511627776)
def q11EdgeS000G000082P07AtanUp : Rat := ((47096689 : Rat) / 68719476736)
def q11EdgeS000G000082P07AtanIndex : Nat := 0
theorem q11EdgeS000G000082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P07AtanArgument = q11EdgeS000G000082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P07AtanArgument = N3.frac (32034995311458929003) (21955088750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955088750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955088749999999 rfl
  have hInt5 : (0 : Int) * 21955088750000000 ≤ (32034995311458929003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32034995311458929003 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P07AtanMagnitude = N3.frac (32034995311458929003) (21955088750000000) := rfl
  have hInt8 : (21955088750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21955088750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32034995311458929003 : Int) * 21955088750000000 = (32034995311458929003 : Int) * 21955088750000000 := rfl
  have hBridge11 : q11EdgeS000G000082P07AtanArgument = q11EdgeS000G000082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P07AtanMagnitude = q11EdgeS000G000082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P07AtanMagnitude = N3.frac (32034995311458929003) (21955088750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955088750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955088749999999 rfl
  have hInt5 : (1 : Int) * 21955088750000000 < (32034995311458929003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32013040222708929002 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21955088750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21955088750000000 * (32034995311458929003 : Int) = (21955088750000000 : Int) * 1 * (32034995311458929003 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P07AtanMagnitude) = N3.frac (21955088750000000) (32034995311458929003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P07AtanReduced = N3.frac (21955088750000000) (32034995311458929003) := rfl
  have hInt14 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21955088750000000 : Int) * 32034995311458929003 = (21955088750000000 : Int) * 32034995311458929003 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P07AtanMagnitude) = q11EdgeS000G000082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P07AtanIndex_exact : atIdx q11EdgeS000G000082P07AtanReduced = q11EdgeS000G000082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P07AtanReduced = N3.frac (21955088750000000) (32034995311458929003) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32034995311458929003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32034995311458929002 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21955088750000000 : Int) * 8 < (1 : Int) * 32034995311458929003 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31859354601458929002 rfl
  have hBridge13 : q11EdgeS000G000082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P07AtanIndex]
theorem q11EdgeS000G000082P07AtanRatio_exact : (q11EdgeS000G000082P07AtanReduced - (q11EdgeS000G000082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P07AtanReduced * ((q11EdgeS000G000082P07AtanIndex : Rat) / 4)) = q11EdgeS000G000082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P07AtanReduced = N3.frac (21955088750000000) (32034995311458929003) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21955088750000000 : Int) * 1 - (0 : Int) * 32034995311458929003) * (32034995311458929003 : Int) = (21955088750000000 : Int) * 32034995311458929003 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P07AtanReduced - ((q11EdgeS000G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (21955088750000000) (32034995311458929003) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21955088750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32034995311458929003 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P07AtanReduced * ((q11EdgeS000G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P07AtanReduced * ((q11EdgeS000G000082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21955088750000000 : Int) * 1 * (32034995311458929003 : Int) = (21955088750000000 : Int) * 32034995311458929003 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P07AtanReduced - ((q11EdgeS000G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P07AtanReduced * ((q11EdgeS000G000082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21955088750000000) (32034995311458929003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P07AtanRatio = N3.frac (21955088750000000) (32034995311458929003) := rfl
  have hInt35 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32034995311458929003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21955088750000000 : Int) * 32034995311458929003 = (21955088750000000 : Int) * 32034995311458929003 := rfl
  have hBridge38 : ((q11EdgeS000G000082P07AtanReduced - ((q11EdgeS000G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P07AtanReduced * ((q11EdgeS000G000082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P07AtanDown_exact : rdn q11EdgeS000G000082P07AtanRatio = q11EdgeS000G000082P07AtanDown := by
  have hBridge1 : q11EdgeS000G000082P07AtanRatio = N3.frac (21955088750000000) (32034995311458929003) := rfl
  have hInt2 : 0 < (32034995311458929003 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (753547023 : Int) * 32034995311458929003 ≤ (21955088750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20710211383020991931 rfl
  have hInt4 : (21955088750000000 : Int) * 1099511627776 < ((753547023 : Int)+1) * 32034995311458929003 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11324783928437937071 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P07AtanRatio) = N3.frac (753547023) 1099511627776 := root129_rdn_cert (753547023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (753547023 : Int) * 1099511627776 = (753547023 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P07AtanRatio) = q11EdgeS000G000082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P07AtanUp_exact : rup q11EdgeS000G000082P07AtanRatio = q11EdgeS000G000082P07AtanUp := by
  have hBridge1 : q11EdgeS000G000082P07AtanRatio = N3.frac (21955088750000000) (32034995311458929003) := rfl
  have hInt2 : 0 < (32034995311458929003 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((753547024 : Int)-1) * 32034995311458929003 < (21955088750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20710211383020991930 rfl
  have hInt4 : (21955088750000000 : Int) * 1099511627776 ≤ (753547024 : Int) * 32034995311458929003 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11324783928437937072 rfl
  have hBridge5 : (rup q11EdgeS000G000082P07AtanRatio) = N3.frac (753547024) 1099511627776 := root129_rup_cert (753547024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P07AtanUp = N3.frac (47096689) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (753547024 : Int) * 68719476736 = (47096689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P07AtanRatio) = q11EdgeS000G000082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P07AtanH0 : Rat := ((994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G000082P07AtanH1 : Rat := ((822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G000082P07AtanH2 : Rat := ((136047178344055696337504585259577201137448006199913451917429904690088476157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G000082P07AtanH3 : Rat := ((16076512137526094055109081671505635259197589693511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G000082P07AtanH4 : Rat := ((13298178905262878072305175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P07AtanP1 : Rat := ((567833115872162529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082P07AtanP2 : Rat := ((322434447481088757017363146991675841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082P07AtanP3 : Rat := ((183088956977705775640471474836216111056933458434761889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082P07AtanP4 : Rat := ((103963972922434983885068103525392905400158572260693815807332545623057281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082P07AtanP5 : Rat := ((59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082P07AtanP6 : Rat := ((33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082P07AtanH6_exact : hsum (-q11EdgeS000G000082P07AtanDown ^ 2) 6 0 = q11EdgeS000G000082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge8 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (-567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P07AtanH5_exact : hsum (-q11EdgeS000G000082P07AtanDown ^ 2) 5 1 = q11EdgeS000G000082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge8 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (-567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-567833115872162529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH6)) = q11EdgeS000G000082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P07AtanDown ^ 2) 5 0 q11EdgeS000G000082P07AtanH6 q11EdgeS000G000082P07AtanH5 q11EdgeS000G000082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f47989d016a6d13f : q11EdgeS000G000082P07AtanH4 = N3.frac (13298178905262878072305175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanH4_exact : hsum (-q11EdgeS000G000082P07AtanDown ^ 2) 4 2 = q11EdgeS000G000082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge8 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (-567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P07AtanH4 = N3.frac (13298178905262878072305175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f47989d016a6d13f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-567833115872162529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-567833115872162529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH5) = N3.frac (-567833115872162529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-567833115872162529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298178905262878072305175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH5)) = N3.frac (13298178905262878072305175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298178905262878072305175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298178905262878072305175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH5)) = q11EdgeS000G000082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P07AtanDown ^ 2) 4 1 q11EdgeS000G000082P07AtanH5 q11EdgeS000G000082P07AtanH4 q11EdgeS000G000082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c126b42625d54e34 : q11EdgeS000G000082P07AtanH3 = N3.frac (16076512137526094055109081671505635259197589693511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanH3_exact : hsum (-q11EdgeS000G000082P07AtanDown ^ 2) 3 3 = q11EdgeS000G000082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge8 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (-567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P07AtanH3 = N3.frac (16076512137526094055109081671505635259197589693511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c126b42625d54e34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P07AtanH4 = N3.frac (13298178905262878072305175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f47989d016a6d13f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-567833115872162529 : Int) * (13298178905262878072305175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-839016262577875921641196211136716809754175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH4) = N3.frac (-839016262577875921641196211136716809754175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-839016262577875921641196211136716809754175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076512137526094055109081671505635259197589693511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH4)) = N3.frac (16076512137526094055109081671505635259197589693511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076512137526094055109081671505635259197589693511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076512137526094055109081671505635259197589693511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH4)) = q11EdgeS000G000082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P07AtanDown ^ 2) 3 2 q11EdgeS000G000082P07AtanH4 q11EdgeS000G000082P07AtanH3 q11EdgeS000G000082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48fa9bfa96ca63c1 : q11EdgeS000G000082P07AtanH2 = N3.frac (136047178344055696337504585259577201137448006199913451917429904690088476157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanH2_exact : hsum (-q11EdgeS000G000082P07AtanDown ^ 2) 2 4 = q11EdgeS000G000082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge8 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (-567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P07AtanH2 = N3.frac (136047178344055696337504585259577201137448006199913451917429904690088476157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48fa9bfa96ca63c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P07AtanH3 = N3.frac (16076512137526094055109081671505635259197589693511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c126b42625d54e34
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-567833115872162529 : Int) * (16076512137526094055109081671505635259197589693511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9128775979408081864459525504916253650771901841571586754561888649319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH3) = N3.frac (-9128775979408081864459525504916253650771901841571586754561888649319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9128775979408081864459525504916253650771901841571586754561888649319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047178344055696337504585259577201137448006199913451917429904690088476157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH3)) = N3.frac (136047178344055696337504585259577201137448006199913451917429904690088476157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047178344055696337504585259577201137448006199913451917429904690088476157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047178344055696337504585259577201137448006199913451917429904690088476157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH3)) = q11EdgeS000G000082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P07AtanDown ^ 2) 2 3 q11EdgeS000G000082P07AtanH3 q11EdgeS000G000082P07AtanH2 q11EdgeS000G000082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86c56b23e3db34c6 : q11EdgeS000G000082P07AtanH1 = N3.frac (822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanH1_exact : hsum (-q11EdgeS000G000082P07AtanDown ^ 2) 1 5 = q11EdgeS000G000082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge8 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (-567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P07AtanH1 = N3.frac (822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86c56b23e3db34c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P07AtanH2 = N3.frac (136047178344055696337504585259577201137448006199913451917429904690088476157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48fa9bfa96ca63c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-567833115872162529 : Int) * (136047178344055696337504585259577201137448006199913451917429904690088476157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-77252093184720938912684968209302842333947617725814497826001141379751613896569065653845321053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH2) = N3.frac (-77252093184720938912684968209302842333947617725814497826001141379751613896569065653845321053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-77252093184720938912684968209302842333947617725814497826001141379751613896569065653845321053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH2)) = N3.frac (822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH2)) = q11EdgeS000G000082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P07AtanDown ^ 2) 1 4 q11EdgeS000G000082P07AtanH2 q11EdgeS000G000082P07AtanH1 q11EdgeS000G000082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_05ad8a7d2eb58244 : q11EdgeS000G000082P07AtanH0 = N3.frac (994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanH0_exact : hsum (-q11EdgeS000G000082P07AtanDown ^ 2) 0 6 = q11EdgeS000G000082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge8 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (-567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P07AtanH0 = N3.frac (994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05ad8a7d2eb58244
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P07AtanH1 = N3.frac (822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86c56b23e3db34c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-567833115872162529 : Int) * (822354777073270827559266618820372936213514239264458138986117541008130455170704922051643441934618601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-155653425139290993119687104848767620495823850783175612247330325126517575714287166659340006010788439822244575566200643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH1) = N3.frac (-155653425139290993119687104848767620495823850783175612247330325126517575714287166659340006010788439822244575566200643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-155653425139290993119687104848767620495823850783175612247330325126517575714287166659340006010788439822244575566200643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH1)) = N3.frac (994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P07AtanDown ^ 2)) * q11EdgeS000G000082P07AtanH1)) = q11EdgeS000G000082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P07AtanDown ^ 2) 0 5 q11EdgeS000G000082P07AtanH1 q11EdgeS000G000082P07AtanH0 q11EdgeS000G000082P07AtanH1_exact hBridge33
theorem q11EdgeS000G000082P07AtanP0_exact : (q11EdgeS000G000082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7edee6becfd85c94 : q11EdgeS000G000082P07AtanP1 = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanP1_exact : (q11EdgeS000G000082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P07AtanP1 = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7edee6becfd85c94
  have hBridge2 : q11EdgeS000G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge10 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (567833115872162529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P07AtanP0 * (q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (567833115872162529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (567833115872162529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P07AtanP0 * (q11EdgeS000G000082P07AtanDown ^ 2)) = q11EdgeS000G000082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07AtanDown ^ 2) 0 q11EdgeS000G000082P07AtanP0 q11EdgeS000G000082P07AtanP1 q11EdgeS000G000082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11b4c7572a59f097 : q11EdgeS000G000082P07AtanP2 = N3.frac (322434447481088757017363146991675841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanP2_exact : (q11EdgeS000G000082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P07AtanP2 = N3.frac (322434447481088757017363146991675841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11b4c7572a59f097
  have hBridge2 : q11EdgeS000G000082P07AtanP1 = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7edee6becfd85c94
  have hBridge3 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge10 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (567833115872162529 : Int) * (567833115872162529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (322434447481088757017363146991675841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P07AtanP1 * (q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (322434447481088757017363146991675841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322434447481088757017363146991675841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (322434447481088757017363146991675841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P07AtanP1 * (q11EdgeS000G000082P07AtanDown ^ 2)) = q11EdgeS000G000082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07AtanDown ^ 2) 1 q11EdgeS000G000082P07AtanP1 q11EdgeS000G000082P07AtanP2 q11EdgeS000G000082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3f96359ecc779c2d : q11EdgeS000G000082P07AtanP3 = N3.frac (183088956977705775640471474836216111056933458434761889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanP3_exact : (q11EdgeS000G000082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P07AtanP3 = N3.frac (183088956977705775640471474836216111056933458434761889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f96359ecc779c2d
  have hBridge2 : q11EdgeS000G000082P07AtanP2 = N3.frac (322434447481088757017363146991675841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11b4c7572a59f097
  have hBridge3 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge10 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322434447481088757017363146991675841 : Int) * (567833115872162529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (183088956977705775640471474836216111056933458434761889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P07AtanP2 * (q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (183088956977705775640471474836216111056933458434761889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183088956977705775640471474836216111056933458434761889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (183088956977705775640471474836216111056933458434761889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P07AtanP2 * (q11EdgeS000G000082P07AtanDown ^ 2)) = q11EdgeS000G000082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07AtanDown ^ 2) 2 q11EdgeS000G000082P07AtanP2 q11EdgeS000G000082P07AtanP3 q11EdgeS000G000082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d5b9ade19b5441d : q11EdgeS000G000082P07AtanP4 = N3.frac (103963972922434983885068103525392905400158572260693815807332545623057281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanP4_exact : (q11EdgeS000G000082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P07AtanP4 = N3.frac (103963972922434983885068103525392905400158572260693815807332545623057281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d5b9ade19b5441d
  have hBridge2 : q11EdgeS000G000082P07AtanP3 = N3.frac (183088956977705775640471474836216111056933458434761889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f96359ecc779c2d
  have hBridge3 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge10 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183088956977705775640471474836216111056933458434761889 : Int) * (567833115872162529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (103963972922434983885068103525392905400158572260693815807332545623057281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P07AtanP3 * (q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (103963972922434983885068103525392905400158572260693815807332545623057281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103963972922434983885068103525392905400158572260693815807332545623057281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (103963972922434983885068103525392905400158572260693815807332545623057281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P07AtanP3 * (q11EdgeS000G000082P07AtanDown ^ 2)) = q11EdgeS000G000082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07AtanDown ^ 2) 3 q11EdgeS000G000082P07AtanP3 q11EdgeS000G000082P07AtanP4 q11EdgeS000G000082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a86730795bb991b5 : q11EdgeS000G000082P07AtanP5 = N3.frac (59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanP5_exact : (q11EdgeS000G000082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P07AtanP5 = N3.frac (59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a86730795bb991b5
  have hBridge2 : q11EdgeS000G000082P07AtanP4 = N3.frac (103963972922434983885068103525392905400158572260693815807332545623057281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d5b9ade19b5441d
  have hBridge3 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge10 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103963972922434983885068103525392905400158572260693815807332545623057281 : Int) * (567833115872162529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P07AtanP4 * (q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P07AtanP4 * (q11EdgeS000G000082P07AtanDown ^ 2)) = q11EdgeS000G000082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07AtanDown ^ 2) 4 q11EdgeS000G000082P07AtanP4 q11EdgeS000G000082P07AtanP5 q11EdgeS000G000082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8b388ffadd4e4743 : q11EdgeS000G000082P07AtanP6 = N3.frac (33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanP6_exact : (q11EdgeS000G000082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P07AtanP6 = N3.frac (33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8b388ffadd4e4743
  have hBridge2 : q11EdgeS000G000082P07AtanP5 = N3.frac (59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a86730795bb991b5
  have hBridge3 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (753547023 : Int) * (753547023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (567833115872162529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P07AtanDown ^ 2) = (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanDown) := pow_two q11EdgeS000G000082P07AtanDown
  have hBridge10 : (q11EdgeS000G000082P07AtanDown ^ 2) = N3.frac (567833115872162529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59034186682995391833351439595241577580212855673202418875029844911203561428273833908823649 : Int) * (567833115872162529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P07AtanP5 * (q11EdgeS000G000082P07AtanDown ^ 2)) = N3.frac (33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P07AtanP5 * (q11EdgeS000G000082P07AtanDown ^ 2)) = q11EdgeS000G000082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P07AtanDown ^ 2) 5 q11EdgeS000G000082P07AtanP5 q11EdgeS000G000082P07AtanP6 q11EdgeS000G000082P07AtanP5_exact hBridge19
def q11EdgeS000G000082P07AtanSeries : QI := ⟨((11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Rat) / (5005 * 2 ^ 520)), ((11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G000082P07AtanShifted : QI := ⟨((11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Rat) / (5005 * 2 ^ 520)), ((11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G000082P07AtanPositive : QI := ⟨((514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G000082P07AtanValue : QI := ⟨((215794409909 : Rat) / 137438953472), ((863177639637 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_932cd00c0912c08c : q11EdgeS000G000082P07AtanSeries.lo = N3.frac (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b933931c0db366b9 : q11EdgeS000G000082P07AtanSeries.hi = N3.frac (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanSeries_exact : atser q11EdgeS000G000082P07AtanRatio = q11EdgeS000G000082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P07AtanRatio q11EdgeS000G000082P07AtanDown q11EdgeS000G000082P07AtanUp q11EdgeS000G000082P07AtanH0 q11EdgeS000G000082P07AtanP6 q11EdgeS000G000082P07AtanSeries
    q11EdgeS000G000082P07AtanDown_exact q11EdgeS000G000082P07AtanUp_exact q11EdgeS000G000082P07AtanH0_exact q11EdgeS000G000082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P07AtanDown = N3.frac (753547023) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082P07AtanUp = N3.frac (47096689) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G000082P07AtanH0 = N3.frac (994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05ad8a7d2eb58244
  have hBridge7 : q11EdgeS000G000082P07AtanP6 = N3.frac (33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8b388ffadd4e4743
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (753547023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753547023 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (753547023 : Int) * (994166047410034667726535761534054722849316234415400269264191604937824207958908145645246801672847054314382898964932218749117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (749150865393508484192125201207024849522192326029295018257429984402489532004768139481426141500845317712922539597134454835181899228691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanH0) = N3.frac (749150865393508484192125201207024849522192326029295018257429984402489532004768139481426141500845317712922539597134454835181899228691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (753547023 : Int) * (33521566167184196430276891071822102278063058868268096097595211728858981173143658750530117683782224126848321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25260076391579171512682378332866824357235936216457172980220789257336368449835451602789869852453750371105326662098383 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanP6) = N3.frac (25260076391579171512682378332866824357235936216457172980220789257336368449835451602789869852453750371105326662098383) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25260076391579171512682378332866824357235936216457172980220789257336368449835451602789869852453750371105326662098383 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25260076391579171512682378332866824357235936216457172980220789257336368449835451602789869852453750371105326662098383 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanP6) / (13 : Rat)) = N3.frac (25260076391579171512682378332866824357235936216457172980220789257336368449835451602789869852453750371105326662098383) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((749150865393508484192125201207024849522192326029295018257429984402489532004768139481426141500845317712922539597134454835181899228691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25260076391579171512682378332866824357235936216457172980220789257336368449835451602789869852453750371105326662098383 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanH0) - ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanP6) / (13 : Rat))) = N3.frac (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((749150865393508484192125201207024849522192326029295018257429984402489532004768139481426141500845317712922539597134454835181899228691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25260076391579171512682378332866824357235936216457172980220789257336368449835451602789869852453750371105326662098383 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (11773681711491127735614361318431264783634414643386331928230871976833586351267040005950242839814139581341800089477627965466232128743308564365775541677311120463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanH0) + ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanP6) / (13 : Rat))) = N3.frac (11773681711491127735614361318431264783634414643386331928230871976833586351267040005950242839814139581341800089477627965466232128743308564365775541677311120463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47096689 : Int) * 1099511627776 - (753547023 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082P07AtanUp - q11EdgeS000G000082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((11773681711491127735614361318431264783634414643386331928230871976833586351267040005950242839814139581341800089477627965466232128743308564365775541677311120463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanH0) + ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P07AtanUp - q11EdgeS000G000082P07AtanDown)) = N3.frac (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P07AtanSeries.lo = N3.frac (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_932cd00c0912c08c
  have hBridge52 : q11EdgeS000G000082P07AtanSeries.hi = N3.frac (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b933931c0db366b9
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanH0) - ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanP6) / (13 : Rat))) = q11EdgeS000G000082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanH0) + ((q11EdgeS000G000082P07AtanDown * q11EdgeS000G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P07AtanUp - q11EdgeS000G000082P07AtanDown)) = q11EdgeS000G000082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e787c1055d3b26cf : q11EdgeS000G000082P07AtanShifted.lo = N3.frac (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9d9eb4273c8f83f : q11EdgeS000G000082P07AtanShifted.hi = N3.frac (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanShifted_exact : atanS q11EdgeS000G000082P07AtanReduced = q11EdgeS000G000082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P07AtanReduced q11EdgeS000G000082P07AtanRatio q11EdgeS000G000082P07AtanIndex q11EdgeS000G000082P07AtanSeries q11EdgeS000G000082P07AtanShifted
    q11EdgeS000G000082P07AtanIndex_exact q11EdgeS000G000082P07AtanRatio_exact q11EdgeS000G000082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P07AtanSeries.lo = N3.frac (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_932cd00c0912c08c
  have hBridge5 : q11EdgeS000G000082P07AtanSeries.hi = N3.frac (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b933931c0db366b9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P07AtanSeries.lo) = N3.frac (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P07AtanSeries.hi) = N3.frac (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P07AtanShifted.lo = N3.frac (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e787c1055d3b26cf
  have hBridge17 : q11EdgeS000G000082P07AtanShifted.hi = N3.frac (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9d9eb4273c8f83f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P07AtanSeries.lo) = q11EdgeS000G000082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P07AtanSeries.hi) = q11EdgeS000G000082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_99af684c55394568 : q11EdgeS000G000082P07AtanPositive.lo = N3.frac (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c38f222b5fba2b35 : q11EdgeS000G000082P07AtanPositive.hi = N3.frac (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P07AtanPositive_exact : atanP q11EdgeS000G000082P07AtanMagnitude = q11EdgeS000G000082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P07AtanMagnitude q11EdgeS000G000082P07AtanReduced q11EdgeS000G000082P07AtanShifted q11EdgeS000G000082P07AtanPositive
    q11EdgeS000G000082P07AtanReduced_exact q11EdgeS000G000082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P07AtanMagnitude = N3.frac (32034995311458929003) (21955088750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955088750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955088749999999 rfl
  have hInt7 : (1 : Int) * 21955088750000000 < (32034995311458929003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32013040222708929002 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P07AtanShifted.lo = N3.frac (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e787c1055d3b26cf
  have hBridge24 : q11EdgeS000G000082P07AtanShifted.hi = N3.frac (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9d9eb4273c8f83f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (11773681727115479229945902436496158918749212003658065632269052586883666934192025558743169768516271627174577405132561755728872276335025682640613409635293451343 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P07AtanShifted.hi) = N3.frac (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (11773681711491127735614361318431264783614964384564815966166106545517278896511968335063570816619369573613651085771254667732083928956919176580024440147495365553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P07AtanShifted.lo) = N3.frac (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P07AtanPositive.lo = N3.frac (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99af684c55394568
  have hBridge46 : q11EdgeS000G000082P07AtanPositive.hi = N3.frac (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c38f222b5fba2b35
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P07AtanShifted.hi) = q11EdgeS000G000082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P07AtanShifted.lo) = q11EdgeS000G000082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P07AtanValue_exact : atanI q11EdgeS000G000082P07AtanArgument = q11EdgeS000G000082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P07AtanArgument q11EdgeS000G000082P07AtanMagnitude q11EdgeS000G000082P07AtanPositive q11EdgeS000G000082P07AtanValue
    q11EdgeS000G000082P07AtanMagnitude_exact q11EdgeS000G000082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P07AtanArgument = N3.frac (32034995311458929003) (21955088750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955088750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955088749999999 rfl
  have hInt7 : (0 : Int) * 21955088750000000 ≤ (32034995311458929003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32034995311458929003 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P07AtanPositive.lo = N3.frac (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99af684c55394568
  have hBridge10 : q11EdgeS000G000082P07AtanPositive.hi = N3.frac (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c38f222b5fba2b35
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726355279272 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261764762329443520369543972521104316388416280966215755336334181960890653939805325868521740905865156096690578004353860779022790083189967413071454674118670328901416527748661248 rfl
  have hInt13 : (514472612141668321769213872268247424429710444376165423145181806217720686696913081213269821536248364660645305206148476086598386230070379438595722892286012004513001827516656173 : Int) * 1099511627776 < ((1726355279272 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65901637520960280818776316131338358748469587842695030090943283985532339080302597075293595335957850034113179076814902328999857297053160431566730937577867271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P07AtanPositive.lo) = N3.frac (1726355279272) 1099511627776 := root129_rdn_cert (1726355279272 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726355279274 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 261764764130808603704639804198851836357764015686402951042580169967978265861018353237255067294080078206896758948079837051468817264259192082445933970007843007319828135344603135 rfl
  have hInt17 : (514472612141966332625465156330450815470395054387601869951082127324334027016980072661800756976963392916217518451981639485477441414313848881769132885349638343309518866414982611 : Int) * 1099511627776 ≤ (1726355279274 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65901635719595197483680484453590838779121853122507834384697295978444727159089569706560268947742927923906998133088926056553830115983935762192251641688694592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G000082P07AtanPositive.hi) = N3.frac (1726355279274) 1099511627776 := root129_rup_cert (1726355279274 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P07AtanValue.lo = N3.frac (215794409909) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G000082P07AtanValue.hi = N3.frac (863177639637) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726355279272 : Int) * 137438953472 = (215794409909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P07AtanPositive.lo) = q11EdgeS000G000082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726355279274 : Int) * 549755813888 = (863177639637 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P07AtanPositive.hi) = q11EdgeS000G000082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P07 : EV := ⟨⟨((-1058053053389 : Rat) / 1099511627776), ((-529026526693 : Rat) / 549755813888)⟩, ⟨((136313697685 : Rat) / 549755813888), ((545254790743 : Rat) / 2199023255552)⟩, ⟨((215794409909 : Rat) / 137438953472), ((863177639637 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G000082P07AtU_exact : edge q11EdgeS000G000082P07U q11EdgeS000G000082Y = q11EdgeS000G000082P07 := by
  refine q11Edge082_exact q11EdgeS000G000082P07U q11EdgeS000G000082Y q11EdgeS000G000082P07LogArgument q11EdgeS000G000082P07AtanArgument q11EdgeS000G000082P07LogValue q11EdgeS000G000082P07AtanValue q11EdgeS000G000082P07
    q11EdgeS000G000082P07LogArgument_exact q11EdgeS000G000082P07AtanArgument_exact q11EdgeS000G000082P07LogValue_exact q11EdgeS000G000082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P07U = N3.frac (32034995311458929003) (25000003676710375625) := rfl
  have hBridge5 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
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
  have hInt17 : 0 < (25000003676710375625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000003676710375624 rfl
  have hInt18 : (0 : Int) * 25000003676710375625 ≤ (32034995311458929003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32034995311458929003 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P07LogValue.lo = N3.frac (136313697685) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G000082P07LogValue.hi = N3.frac (545254790743) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136313697685 : Int) * (549755813888 : Int) = (136313697685 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.lo) = N3.frac (136313697685) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545254790743 : Int) * (2199023255552 : Int) = (545254790743 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.hi) = N3.frac (545254790743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P07AtanValue.lo = N3.frac (215794409909) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G000082P07AtanValue.hi = N3.frac (863177639637) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136313697685 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413442116203 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413442116203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25000003676710375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32034995311458929003 : Int) * (-413442116203 : Int) * (13743897368492904982176071680000 : Int) = (-13244616254122762702320252935609 : Int) * 25000003676710375625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.lo) - (1 : Rat))) = N3.frac (-13244616254122762702320252935609) (13743897368492904982176071680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3303821482810794466869248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (215794409909 : Int) * (3303821482810794466869248 : Int) = (4555562905101898484375 : Int) * 40000005882736601 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P07AtanValue.lo) = N3.frac (4555562905101898484375) (3303821482810794466869248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3303821482810794466869248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13743897368492904982176071680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13244616254122762702320252935609 : Int) * 3303821482810794466869248 + (4555562905101898484375 : Int) * 13743897368492904982176071680000) * (13743897368492904982176071680000 : Int) = (-13225665112437538804625252935609 : Int) * 13743897368492904982176071680000 * 3303821482810794466869248 := rfl
  have hBridge57 : ((q11EdgeS000G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P07AtanValue.lo)) = N3.frac (-13225665112437538804625252935609) (13743897368492904982176071680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545254790743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653768464809 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653768464809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25000003676710375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32034995311458929003 : Int) * (-1653768464809 : Int) * (54975589473971619928704286720000 : Int) = (-52978465016394945823346634955427 : Int) * 25000003676710375625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.hi) - (1 : Rat))) = N3.frac (-52978465016394945823346634955427) (54975589473971619928704286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (863177639637 : Int) * (171798717106161312277200896 : Int) = (236889271065573159796875 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P07AtanValue.hi) = N3.frac (236889271065573159796875) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (54975589473971619928704286720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52978465016394945823346634955427 : Int) * 171798717106161312277200896 + (236889271065573159796875 : Int) * 54975589473971619928704286720000) * (54975589473971619928704286720000 : Int) = (-52902660449653962412211634955427 : Int) * 54975589473971619928704286720000 * 171798717106161312277200896 := rfl
  have hBridge77 : ((q11EdgeS000G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P07AtanValue.hi)) = N3.frac (-52902660449653962412211634955427) (54975589473971619928704286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13743897368492904982176071680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1058053053389 : Int) * 13743897368492904982176071680000 ≤ (-13225665112437538804625252935609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2507847373366169730156819644416 rfl
  have hInt80 : (-13225665112437538804625252935609 : Int) * 1099511627776 < ((-1058053053389 : Int)+1) * 13743897368492904982176071680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11236049995126735252019252035583 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P07AtanValue.lo))) = N3.frac (-1058053053389) 1099511627776 := root129_rdn_cert (-1058053053389 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (54975589473971619928704286720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1058053053386 : Int)-1) * 54975589473971619928704286720000 < (-52902660449653962412211634955427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5845319569095560644073145499647 rfl
  have hInt84 : (-52902660449653962412211634955427 : Int) * 1099511627776 ≤ (-1058053053386 : Int) * 54975589473971619928704286720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49130269904876059284631141220352 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P07AtanValue.hi))) = N3.frac (-1058053053386) 1099511627776 := root129_rup_cert (-1058053053386 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P07.g.lo = N3.frac (-1058053053389) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1058053053389 : Int) * 1099511627776 = (-1058053053389 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P07AtanValue.lo))) = q11EdgeS000G000082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P07.g.hi = N3.frac (-529026526693) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1058053053386 : Int) * 549755813888 = (-529026526693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P07AtanValue.hi))) = q11EdgeS000G000082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P07.l.lo = N3.frac (136313697685) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136313697685 : Int) * 549755813888 = (136313697685 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.lo) = q11EdgeS000G000082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P07.l.hi = N3.frac (545254790743) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545254790743 : Int) * 2199023255552 = (545254790743 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P07LogValue.hi) = q11EdgeS000G000082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P07.a.lo = N3.frac (215794409909) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215794409909 : Int) * 137438953472 = (215794409909 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G000082P07AtanValue.lo = q11EdgeS000G000082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P07.a.hi = N3.frac (863177639637) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (863177639637 : Int) * 549755813888 = (863177639637 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G000082P07AtanValue.hi = q11EdgeS000G000082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P07_exact : edge (q11EdgeS000G000082X - pinnedEdge 7) q11EdgeS000G000082Y = q11EdgeS000G000082P07 := by
  rw [q11EdgeS000G000082P07U_exact]
  exact q11EdgeS000G000082P07AtU_exact

end Li2Lean.P0.Q11Data
end
