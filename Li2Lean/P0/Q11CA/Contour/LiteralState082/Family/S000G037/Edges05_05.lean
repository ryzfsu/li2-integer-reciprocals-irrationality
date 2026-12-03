/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082P05U : Rat := ((956594640231033621253 : Rat) / 625517323223728422500)
def q11EdgeS000G037082P05LogArgument : Rat := ((916768864917212035324352551989274653290009 : Rat) / 391271921652978336892480342034338506250000)
def q11EdgeS000G037082P05AtanArgument : Rat := ((956594640231033621253 : Rat) / 41177168412500000000)
theorem q11EdgeS000G037082P05U_exact : q11EdgeS000G037082X - pinnedEdge 5 = q11EdgeS000G037082P05U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 32 - (28 : Int) * 1251034646447456845000) * (625517323223728422500 : Int) = (956594640231033621253 : Int) * 1251034646447456845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G037082X - pinnedEdge 5) = N3.frac (956594640231033621253) (625517323223728422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082P05U = N3.frac (956594640231033621253) (625517323223728422500) := rfl
  have hInt9 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (956594640231033621253 : Int) * 625517323223728422500 = (956594640231033621253 : Int) * 625517323223728422500 := rfl
  have hBridge12 : (q11EdgeS000G037082X - pinnedEdge 5) = q11EdgeS000G037082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082P05LogArgument_exact : q11EdgeS000G037082P05U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082P05LogArgument := by
  have hBridge1 : q11EdgeS000G037082P05U = N3.frac (956594640231033621253) (625517323223728422500) := rfl
  have hInt2 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956594640231033621253 : Int) * (956594640231033621253 : Int) * (391271921652978336892480342034338506250000 : Int) = (915073305718740647554196301989274653290009 : Int) * 625517323223728422500 * 625517323223728422500 := rfl
  have hBridge6 : (q11EdgeS000G037082P05U * q11EdgeS000G037082P05U) = N3.frac (915073305718740647554196301989274653290009) (391271921652978336892480342034338506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05U ^ 2) = (q11EdgeS000G037082P05U * q11EdgeS000G037082P05U) := pow_two q11EdgeS000G037082P05U
  have hBridge8 : (q11EdgeS000G037082P05U ^ 2) = N3.frac (915073305718740647554196301989274653290009) (391271921652978336892480342034338506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((915073305718740647554196301989274653290009 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 391271921652978336892480342034338506250000) * (391271921652978336892480342034338506250000 : Int) = (916768864917212035324352551989274653290009 : Int) * 391271921652978336892480342034338506250000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082P05U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (916768864917212035324352551989274653290009) (391271921652978336892480342034338506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082P05LogArgument = N3.frac (916768864917212035324352551989274653290009) (391271921652978336892480342034338506250000) := rfl
  have hInt23 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916768864917212035324352551989274653290009 : Int) * 391271921652978336892480342034338506250000 = (916768864917212035324352551989274653290009 : Int) * 391271921652978336892480342034338506250000 := rfl
  have hBridge26 : ((q11EdgeS000G037082P05U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082P05AtanArgument_exact : q11EdgeS000G037082P05U / q11EdgeS000G037082Y = q11EdgeS000G037082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G037082P05U = N3.frac (956594640231033621253) (625517323223728422500) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (956594640231033621253 : Int) * 250206929289491369 * (41177168412500000000 : Int) = (956594640231033621253 : Int) * 625517323223728422500 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082P05U / q11EdgeS000G037082Y) = N3.frac (956594640231033621253) (41177168412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082P05AtanArgument = N3.frac (956594640231033621253) (41177168412500000000) := rfl
  have hInt10 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956594640231033621253 : Int) * 41177168412500000000 = (956594640231033621253 : Int) * 41177168412500000000 := rfl
  have hBridge13 : (q11EdgeS000G037082P05U / q11EdgeS000G037082Y) = q11EdgeS000G037082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082P05LogK : Int := 1
def q11EdgeS000G037082P05LogDown : Rat := ((1288104220079 : Rat) / 1099511627776)
def q11EdgeS000G037082P05LogUp : Rat := ((80506513755 : Rat) / 68719476736)
def q11EdgeS000G037082P05LogY : Rat := ((188592592303 : Rat) / 2387615847855)
theorem q11EdgeS000G037082P05LogK_exact : logRed q11EdgeS000G037082P05LogArgument = q11EdgeS000G037082P05LogK := by
  have hBridge1 : q11EdgeS000G037082P05LogArgument = N3.frac (916768864917212035324352551989274653290009) (391271921652978336892480342034338506250000) := rfl
  have hInt2 : (391271921652978336892480342034338506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11370557107024801310126252047336785298889 : Int) * 916768864917212035324352551989274653290009 + (-26641760258301216146973271287200312024202 : Int) * 391271921652978336892480342034338506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082P05LogArgument.num = (916768864917212035324352551989274653290009 : Int) ∧ q11EdgeS000G037082P05LogArgument.den = (391271921652978336892480342034338506250000 : Nat) := N3.canonical hInt2 (11370557107024801310126252047336785298889) (-26641760258301216146973271287200312024202) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916768864917212035324352551989274653290009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916768864917212035324352551989274653290009 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916768864917212035324352551989274653290009 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391271921652978336892480342034338506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391271921652978336892480342034338506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391271921652978336892480342034338506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782543843305956673784960684068677012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916768864917212035324352551989274653290009 : Int) * 1 * (782543843305956673784960684068677012500000 : Int) = (916768864917212035324352551989274653290009 : Int) * 391271921652978336892480342034338506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082P05LogArgument / pow2z (1 : Int)) = N3.frac (916768864917212035324352551989274653290009) (782543843305956673784960684068677012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (782543843305956673784960684068677012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782543843305956673784960684068677012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916768864917212035324352551989274653290009 : Int) * 3 ≤ (4 : Int) * 782543843305956673784960684068677012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379868778472190589166785080306884090129973 rfl
  have hBridge42 : (q11EdgeS000G037082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (782543843305956673784960684068677012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782543843305956673784960684068677012499999 rfl
  have hInt45 : (2 : Int) * 782543843305956673784960684068677012500000 ≤ (916768864917212035324352551989274653290009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185218908139722758403136287830469934870027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G037082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G037082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916768864917212035324352551989274653290009 : Int) - (Nat.log2 391271921652978336892480342034338506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G037082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G037082P05LogDown_exact : rdn (q11EdgeS000G037082P05LogArgument / pow2z q11EdgeS000G037082P05LogK) = q11EdgeS000G037082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogArgument = N3.frac (916768864917212035324352551989274653290009) (391271921652978336892480342034338506250000) := rfl
  have hInt10 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782543843305956673784960684068677012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916768864917212035324352551989274653290009 : Int) * 1 * (782543843305956673784960684068677012500000 : Int) = (916768864917212035324352551989274653290009 : Int) * 391271921652978336892480342034338506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P05LogArgument / pow2z q11EdgeS000G037082P05LogK) = N3.frac (916768864917212035324352551989274653290009) (782543843305956673784960684068677012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782543843305956673784960684068677012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288104220079 : Int) * 782543843305956673784960684068677012500000 ≤ (916768864917212035324352551989274653290009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237158178475079659065517272767595400189984 rfl
  have hInt18 : (916768864917212035324352551989274653290009 : Int) * 1099511627776 < ((1288104220079 : Int)+1) * 782543843305956673784960684068677012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545385664830877014719443411301081612310015 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082P05LogArgument / pow2z q11EdgeS000G037082P05LogK)) = N3.frac (1288104220079) 1099511627776 := root129_rdn_cert (1288104220079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P05LogDown = N3.frac (1288104220079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288104220079 : Int) * 1099511627776 = (1288104220079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082P05LogArgument / pow2z q11EdgeS000G037082P05LogK)) = q11EdgeS000G037082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P05LogUp_exact : rup (q11EdgeS000G037082P05LogArgument / pow2z q11EdgeS000G037082P05LogK) = q11EdgeS000G037082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogArgument = N3.frac (916768864917212035324352551989274653290009) (391271921652978336892480342034338506250000) := rfl
  have hInt10 : (391271921652978336892480342034338506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782543843305956673784960684068677012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916768864917212035324352551989274653290009 : Int) * 1 * (782543843305956673784960684068677012500000 : Int) = (916768864917212035324352551989274653290009 : Int) * 391271921652978336892480342034338506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P05LogArgument / pow2z q11EdgeS000G037082P05LogK) = N3.frac (916768864917212035324352551989274653290009) (782543843305956673784960684068677012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782543843305956673784960684068677012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288104220080 : Int)-1) * 782543843305956673784960684068677012500000 < (916768864917212035324352551989274653290009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237158178475079659065517272767595400189983 rfl
  have hInt18 : (916768864917212035324352551989274653290009 : Int) * 1099511627776 ≤ (1288104220080 : Int) * 782543843305956673784960684068677012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545385664830877014719443411301081612310016 rfl
  have hBridge19 : (rup (q11EdgeS000G037082P05LogArgument / pow2z q11EdgeS000G037082P05LogK)) = N3.frac (1288104220080) 1099511627776 := root129_rup_cert (1288104220080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082P05LogUp = N3.frac (80506513755) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288104220080 : Int) * 68719476736 = (80506513755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082P05LogArgument / pow2z q11EdgeS000G037082P05LogK)) = q11EdgeS000G037082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082P05LogY_exact : logCoordinate q11EdgeS000G037082P05LogDown = q11EdgeS000G037082P05LogY := by
  have hBridge1 : q11EdgeS000G037082P05LogDown = N3.frac (1288104220079) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288104220079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188592592303 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082P05LogDown - (1 : Rat)) = N3.frac (188592592303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288104220079 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387615847855 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082P05LogDown + (1 : Rat)) = N3.frac (2387615847855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188592592303 : Int) * 1099511627776 * (2387615847855 : Int) = (188592592303 : Int) * 1099511627776 * (2387615847855 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082P05LogDown - (1 : Rat)) / (q11EdgeS000G037082P05LogDown + (1 : Rat))) = N3.frac (188592592303) (2387615847855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082P05LogDown = ((q11EdgeS000G037082P05LogDown - (1 : Rat)) / (q11EdgeS000G037082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082P05LogDown = N3.frac (188592592303) (2387615847855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt23 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188592592303 : Int) * 2387615847855 = (188592592303 : Int) * 2387615847855 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082P05LogDown = q11EdgeS000G037082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082P05LogH0 : Rat := ((7373952820355547337803158217894254757088030220503413103780117079710746102606956405935495933386916725850731295902689286020836 : Rat) / 7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875)
def q11EdgeS000G037082P05LogH1 : Rat := ((431891363822759730628783236551999821011546370089216594467184914860344330636362031956072340197436529 : Rat) / 1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875)
def q11EdgeS000G037082P05LogH2 : Rat := ((45489107170103075306323989853893047416793536887644345878537199070773191456 : Rat) / 226431525740696588794895701839592028990750685611261880433893899239600921875)
def q11EdgeS000G037082P05LogH3 : Rat := ((5701944953839829964622766791819564579990286939209 : Rat) / 39719885436347051344145794424198616013963074061875)
def q11EdgeS000G037082P05LogH4 : Rat := ((778122324679703034107476 : Rat) / 6967533756245761732123475)
def q11EdgeS000G037082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P05LogP1 : Rat := ((35567165871565574843809 : Rat) / 5700709436928350508101025)
def q11EdgeS000G037082P05LogP2 : Rat := ((1265023288135458977205759115789227574745628481 : Rat) / 32498088084283951099755649983435231284151606050625)
def q11EdgeS000G037082P05LogP3 : Rat := ((44993293120507161107595202381613426329112589147220286652047116924129 : Rat) / 185262157424206299923096483323302569174250560954668811264095008468764390625)
def q11EdgeS000G037082P05LogP4 : Rat := ((1600283919525048465486242032888953130878764852842963554766041771477575220885832019678367361 : Rat) / 1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625)
def q11EdgeS000G037082P05LogP5 : Rat := ((56917563607346494639098622663544169794499341820708869634133098266349078130566450274441981118310140065613698518049 : Rat) / 6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625)
def q11EdgeS000G037082P05LogP6 : Rat := ((2024396425827877031146446810512367171153427095327376049955727709955365969484903160643117672223449915590546023218866050856755377942408641 : Rat) / 34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625)
theorem q11EdgeS000G037082P05LogH6_exact : hsum (q11EdgeS000G037082P05LogY ^ 2) 6 0 = q11EdgeS000G037082P05LogH6 := by
  have hBridge1 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt2 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge6 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge8 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082P05LogH5_exact : hsum (q11EdgeS000G037082P05LogY ^ 2) 5 1 = q11EdgeS000G037082P05LogH5 := by
  have hBridge1 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt2 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge6 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge8 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35567165871565574843809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5700709436928350508101025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH6)) = q11EdgeS000G037082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 5 0 q11EdgeS000G037082P05LogH6 q11EdgeS000G037082P05LogH5 q11EdgeS000G037082P05LogH6_exact hBridge32
theorem q11EdgeS000G037082P05LogH4_exact : hsum (q11EdgeS000G037082P05LogY ^ 2) 4 2 = q11EdgeS000G037082P05LogH4 := by
  have hBridge1 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt2 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge6 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge8 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogH4 = N3.frac (778122324679703034107476) (6967533756245761732123475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62707803806211855589111275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35567165871565574843809 : Int) * (1 : Int) * (62707803806211855589111275 : Int) = (35567165871565574843809 : Int) * 5700709436928350508101025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH5) = N3.frac (35567165871565574843809) (62707803806211855589111275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62707803806211855589111275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6967533756245761732123475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62707803806211855589111275 + (35567165871565574843809 : Int) * 9) * (6967533756245761732123475 : Int) = (778122324679703034107476 : Int) * 9 * 62707803806211855589111275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH5)) = N3.frac (778122324679703034107476) (6967533756245761732123475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6967533756245761732123475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6967533756245761732123475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (778122324679703034107476 : Int) * 6967533756245761732123475 = (778122324679703034107476 : Int) * 6967533756245761732123475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH5)) = q11EdgeS000G037082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 4 1 q11EdgeS000G037082P05LogH5 q11EdgeS000G037082P05LogH4 q11EdgeS000G037082P05LogH5_exact hBridge32
theorem q11EdgeS000G037082P05LogH3_exact : hsum (q11EdgeS000G037082P05LogY ^ 2) 3 3 = q11EdgeS000G037082P05LogH3 := by
  have hBridge1 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt2 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge6 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge8 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogH3 = N3.frac (5701944953839829964622766791819564579990286939209) (39719885436347051344145794424198616013963074061875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P05LogH4 = N3.frac (778122324679703034107476) (6967533756245761732123475) := rfl
  have hInt19 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6967533756245761732123475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39719885436347051344145794424198616013963074061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35567165871565574843809 : Int) * (778122324679703034107476 : Int) * (39719885436347051344145794424198616013963074061875 : Int) = (27675605790251201173367588362619435138419216084 : Int) * 5700709436928350508101025 * 6967533756245761732123475 := rfl
  have hBridge23 : ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH4) = N3.frac (27675605790251201173367588362619435138419216084) (39719885436347051344145794424198616013963074061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39719885436347051344145794424198616013963074061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39719885436347051344145794424198616013963074061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39719885436347051344145794424198616013963074061875 + (27675605790251201173367588362619435138419216084 : Int) * 7) * (39719885436347051344145794424198616013963074061875 : Int) = (5701944953839829964622766791819564579990286939209 : Int) * 7 * 39719885436347051344145794424198616013963074061875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH4)) = N3.frac (5701944953839829964622766791819564579990286939209) (39719885436347051344145794424198616013963074061875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39719885436347051344145794424198616013963074061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39719885436347051344145794424198616013963074061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5701944953839829964622766791819564579990286939209 : Int) * 39719885436347051344145794424198616013963074061875 = (5701944953839829964622766791819564579990286939209 : Int) * 39719885436347051344145794424198616013963074061875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH4)) = q11EdgeS000G037082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 3 2 q11EdgeS000G037082P05LogH4 q11EdgeS000G037082P05LogH3 q11EdgeS000G037082P05LogH4_exact hBridge32
theorem q11EdgeS000G037082P05LogH2_exact : hsum (q11EdgeS000G037082P05LogY ^ 2) 2 4 = q11EdgeS000G037082P05LogH2 := by
  have hBridge1 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt2 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge6 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge8 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogH2 = N3.frac (45489107170103075306323989853893047416793536887644345878537199070773191456) (226431525740696588794895701839592028990750685611261880433893899239600921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P05LogH3 = N3.frac (5701944953839829964622766791819564579990286939209) (39719885436347051344145794424198616013963074061875) := rfl
  have hInt19 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39719885436347051344145794424198616013963074061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226431525740696588794895701839592028990750685611261880433893899239600921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35567165871565574843809 : Int) * (5701944953839829964622766791819564579990286939209 : Int) * (226431525740696588794895701839592028990750685611261880433893899239600921875 : Int) = (202802021963757547344849485974641618643399765391969791758419222853007081 : Int) * 5700709436928350508101025 * 39719885436347051344145794424198616013963074061875 := rfl
  have hBridge23 : ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH3) = N3.frac (202802021963757547344849485974641618643399765391969791758419222853007081) (226431525740696588794895701839592028990750685611261880433893899239600921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226431525740696588794895701839592028990750685611261880433893899239600921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226431525740696588794895701839592028990750685611261880433893899239600921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226431525740696588794895701839592028990750685611261880433893899239600921875 + (202802021963757547344849485974641618643399765391969791758419222853007081 : Int) * 5) * (226431525740696588794895701839592028990750685611261880433893899239600921875 : Int) = (45489107170103075306323989853893047416793536887644345878537199070773191456 : Int) * 5 * 226431525740696588794895701839592028990750685611261880433893899239600921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH3)) = N3.frac (45489107170103075306323989853893047416793536887644345878537199070773191456) (226431525740696588794895701839592028990750685611261880433893899239600921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226431525740696588794895701839592028990750685611261880433893899239600921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226431525740696588794895701839592028990750685611261880433893899239600921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45489107170103075306323989853893047416793536887644345878537199070773191456 : Int) * 226431525740696588794895701839592028990750685611261880433893899239600921875 = (45489107170103075306323989853893047416793536887644345878537199070773191456 : Int) * 226431525740696588794895701839592028990750685611261880433893899239600921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH3)) = q11EdgeS000G037082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 2 3 q11EdgeS000G037082P05LogH3 q11EdgeS000G037082P05LogH2 q11EdgeS000G037082P05LogH3_exact hBridge32
theorem q11EdgeS000G037082P05LogH1_exact : hsum (q11EdgeS000G037082P05LogY ^ 2) 1 5 = q11EdgeS000G037082P05LogH1 := by
  have hBridge1 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt2 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge6 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge8 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogH1 = N3.frac (431891363822759730628783236551999821011546370089216594467184914860344330636362031956072340197436529) (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P05LogH2 = N3.frac (45489107170103075306323989853893047416793536887644345878537199070773191456) (226431525740696588794895701839592028990750685611261880433893899239600921875) := rfl
  have hInt19 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (226431525740696588794895701839592028990750685611261880433893899239600921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35567165871565574843809 : Int) * (45489107170103075306323989853893047416793536887644345878537199070773191456 : Int) * (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 : Int) = (1617918620068478986269971391210739827958329058466947575866057909096132817985440885870591653295904 : Int) * 5700709436928350508101025 * 226431525740696588794895701839592028990750685611261880433893899239600921875 := rfl
  have hBridge23 : ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH2) = N3.frac (1617918620068478986269971391210739827958329058466947575866057909096132817985440885870591653295904) (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 + (1617918620068478986269971391210739827958329058466947575866057909096132817985440885870591653295904 : Int) * 3) * (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 : Int) = (431891363822759730628783236551999821011546370089216594467184914860344330636362031956072340197436529 : Int) * 3 * 1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH2)) = N3.frac (431891363822759730628783236551999821011546370089216594467184914860344330636362031956072340197436529) (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431891363822759730628783236551999821011546370089216594467184914860344330636362031956072340197436529 : Int) * 1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 = (431891363822759730628783236551999821011546370089216594467184914860344330636362031956072340197436529 : Int) * 1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH2)) = q11EdgeS000G037082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 1 4 q11EdgeS000G037082P05LogH2 q11EdgeS000G037082P05LogH1 q11EdgeS000G037082P05LogH2_exact hBridge32
theorem q11EdgeS000G037082P05LogH0_exact : hsum (q11EdgeS000G037082P05LogY ^ 2) 0 6 = q11EdgeS000G037082P05LogH0 := by
  have hBridge1 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt2 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge6 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge8 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082P05LogH0 = N3.frac (7373952820355547337803158217894254757088030220503413103780117079710746102606956405935495933386916725850731295902689286020836) (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082P05LogH1 = N3.frac (431891363822759730628783236551999821011546370089216594467184914860344330636362031956072340197436529) (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875) := rfl
  have hInt19 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35567165871565574843809 : Int) * (431891363822759730628783236551999821011546370089216594467184914860344330636362031956072340197436529 : Int) * (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 : Int) = (15361151775580770874889725829158916743052595549646320978508876318077828609716015582435846619276899396493772036111366098961 : Int) * 5700709436928350508101025 * 1290820335608073754927539795482367243550764123092248940673956570853744593455129773210605245632421875 := rfl
  have hBridge23 : ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH1) = N3.frac (15361151775580770874889725829158916743052595549646320978508876318077828609716015582435846619276899396493772036111366098961) (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 + (15361151775580770874889725829158916743052595549646320978508876318077828609716015582435846619276899396493772036111366098961 : Int) * 1) * (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 : Int) = (7373952820355547337803158217894254757088030220503413103780117079710746102606956405935495933386916725850731295902689286020836 : Int) * 1 * 7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH1)) = N3.frac (7373952820355547337803158217894254757088030220503413103780117079710746102606956405935495933386916725850731295902689286020836) (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7373952820355547337803158217894254757088030220503413103780117079710746102606956405935495933386916725850731295902689286020836 : Int) * 7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 = (7373952820355547337803158217894254757088030220503413103780117079710746102606956405935495933386916725850731295902689286020836 : Int) * 7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082P05LogY ^ 2) * q11EdgeS000G037082P05LogH1)) = q11EdgeS000G037082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 0 5 q11EdgeS000G037082P05LogH1 q11EdgeS000G037082P05LogH0 q11EdgeS000G037082P05LogH1_exact hBridge32
theorem q11EdgeS000G037082P05LogP0_exact : (q11EdgeS000G037082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P05LogP0 := by
  have hBridge1 : q11EdgeS000G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082P05LogP1_exact : (q11EdgeS000G037082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P05LogP1 := by
  have hBridge1 : q11EdgeS000G037082P05LogP1 = N3.frac (35567165871565574843809) (5700709436928350508101025) := rfl
  have hBridge2 : q11EdgeS000G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt4 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge8 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge10 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35567165871565574843809 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 1 * 5700709436928350508101025 := rfl
  have hBridge15 : (q11EdgeS000G037082P05LogP0 * (q11EdgeS000G037082P05LogY ^ 2)) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35567165871565574843809 : Int) * 5700709436928350508101025 = (35567165871565574843809 : Int) * 5700709436928350508101025 := rfl
  have hBridge19 : (q11EdgeS000G037082P05LogP0 * (q11EdgeS000G037082P05LogY ^ 2)) = q11EdgeS000G037082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 0 q11EdgeS000G037082P05LogP0 q11EdgeS000G037082P05LogP1 q11EdgeS000G037082P05LogP0_exact hBridge19
theorem q11EdgeS000G037082P05LogP2_exact : (q11EdgeS000G037082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P05LogP2 := by
  have hBridge1 : q11EdgeS000G037082P05LogP2 = N3.frac (1265023288135458977205759115789227574745628481) (32498088084283951099755649983435231284151606050625) := rfl
  have hBridge2 : q11EdgeS000G037082P05LogP1 = N3.frac (35567165871565574843809) (5700709436928350508101025) := rfl
  have hBridge3 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt4 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge8 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge10 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge9.trans hBridge8
  have hInt11 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32498088084283951099755649983435231284151606050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35567165871565574843809 : Int) * (35567165871565574843809 : Int) * (32498088084283951099755649983435231284151606050625 : Int) = (1265023288135458977205759115789227574745628481 : Int) * 5700709436928350508101025 * 5700709436928350508101025 := rfl
  have hBridge15 : (q11EdgeS000G037082P05LogP1 * (q11EdgeS000G037082P05LogY ^ 2)) = N3.frac (1265023288135458977205759115789227574745628481) (32498088084283951099755649983435231284151606050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32498088084283951099755649983435231284151606050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32498088084283951099755649983435231284151606050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1265023288135458977205759115789227574745628481 : Int) * 32498088084283951099755649983435231284151606050625 = (1265023288135458977205759115789227574745628481 : Int) * 32498088084283951099755649983435231284151606050625 := rfl
  have hBridge19 : (q11EdgeS000G037082P05LogP1 * (q11EdgeS000G037082P05LogY ^ 2)) = q11EdgeS000G037082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 1 q11EdgeS000G037082P05LogP1 q11EdgeS000G037082P05LogP2 q11EdgeS000G037082P05LogP1_exact hBridge19
theorem q11EdgeS000G037082P05LogP3_exact : (q11EdgeS000G037082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P05LogP3 := by
  have hBridge1 : q11EdgeS000G037082P05LogP3 = N3.frac (44993293120507161107595202381613426329112589147220286652047116924129) (185262157424206299923096483323302569174250560954668811264095008468764390625) := rfl
  have hBridge2 : q11EdgeS000G037082P05LogP2 = N3.frac (1265023288135458977205759115789227574745628481) (32498088084283951099755649983435231284151606050625) := rfl
  have hBridge3 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt4 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge8 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge10 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge9.trans hBridge8
  have hInt11 : (32498088084283951099755649983435231284151606050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185262157424206299923096483323302569174250560954668811264095008468764390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1265023288135458977205759115789227574745628481 : Int) * (35567165871565574843809 : Int) * (185262157424206299923096483323302569174250560954668811264095008468764390625 : Int) = (44993293120507161107595202381613426329112589147220286652047116924129 : Int) * 32498088084283951099755649983435231284151606050625 * 5700709436928350508101025 := rfl
  have hBridge15 : (q11EdgeS000G037082P05LogP2 * (q11EdgeS000G037082P05LogY ^ 2)) = N3.frac (44993293120507161107595202381613426329112589147220286652047116924129) (185262157424206299923096483323302569174250560954668811264095008468764390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185262157424206299923096483323302569174250560954668811264095008468764390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185262157424206299923096483323302569174250560954668811264095008468764390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44993293120507161107595202381613426329112589147220286652047116924129 : Int) * 185262157424206299923096483323302569174250560954668811264095008468764390625 = (44993293120507161107595202381613426329112589147220286652047116924129 : Int) * 185262157424206299923096483323302569174250560954668811264095008468764390625 := rfl
  have hBridge19 : (q11EdgeS000G037082P05LogP2 * (q11EdgeS000G037082P05LogY ^ 2)) = q11EdgeS000G037082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 2 q11EdgeS000G037082P05LogP2 q11EdgeS000G037082P05LogP3 q11EdgeS000G037082P05LogP2_exact hBridge19
theorem q11EdgeS000G037082P05LogP4_exact : (q11EdgeS000G037082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P05LogP4 := by
  have hBridge1 : q11EdgeS000G037082P05LogP4 = N3.frac (1600283919525048465486242032888953130878764852842963554766041771477575220885832019678367361) (1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625) := rfl
  have hBridge2 : q11EdgeS000G037082P05LogP3 = N3.frac (44993293120507161107595202381613426329112589147220286652047116924129) (185262157424206299923096483323302569174250560954668811264095008468764390625) := rfl
  have hBridge3 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt4 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge8 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge10 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge9.trans hBridge8
  have hInt11 : (185262157424206299923096483323302569174250560954668811264095008468764390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44993293120507161107595202381613426329112589147220286652047116924129 : Int) * (35567165871565574843809 : Int) * (1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625 : Int) = (1600283919525048465486242032888953130878764852842963554766041771477575220885832019678367361 : Int) * 185262157424206299923096483323302569174250560954668811264095008468764390625 * 5700709436928350508101025 := rfl
  have hBridge15 : (q11EdgeS000G037082P05LogP3 * (q11EdgeS000G037082P05LogY ^ 2)) = N3.frac (1600283919525048465486242032888953130878764852842963554766041771477575220885832019678367361) (1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600283919525048465486242032888953130878764852842963554766041771477575220885832019678367361 : Int) * 1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625 = (1600283919525048465486242032888953130878764852842963554766041771477575220885832019678367361 : Int) * 1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625 := rfl
  have hBridge19 : (q11EdgeS000G037082P05LogP3 * (q11EdgeS000G037082P05LogY ^ 2)) = q11EdgeS000G037082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 3 q11EdgeS000G037082P05LogP3 q11EdgeS000G037082P05LogP4 q11EdgeS000G037082P05LogP3_exact hBridge19
theorem q11EdgeS000G037082P05LogP5_exact : (q11EdgeS000G037082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P05LogP5 := by
  have hBridge1 : q11EdgeS000G037082P05LogP5 = N3.frac (56917563607346494639098622663544169794499341820708869634133098266349078130566450274441981118310140065613698518049) (6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625) := rfl
  have hBridge2 : q11EdgeS000G037082P05LogP4 = N3.frac (1600283919525048465486242032888953130878764852842963554766041771477575220885832019678367361) (1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625) := rfl
  have hBridge3 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt4 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge8 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge10 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge9.trans hBridge8
  have hInt11 : (1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1600283919525048465486242032888953130878764852842963554766041771477575220885832019678367361 : Int) * (35567165871565574843809 : Int) * (6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625 : Int) = (56917563607346494639098622663544169794499341820708869634133098266349078130566450274441981118310140065613698518049 : Int) * 1056125729133878526758896196303755017450625191620930951460509921607609212826924359899586110062890625 * 5700709436928350508101025 := rfl
  have hBridge15 : (q11EdgeS000G037082P05LogP4 * (q11EdgeS000G037082P05LogY ^ 2)) = N3.frac (56917563607346494639098622663544169794499341820708869634133098266349078130566450274441981118310140065613698518049) (6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56917563607346494639098622663544169794499341820708869634133098266349078130566450274441981118310140065613698518049 : Int) * 6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625 = (56917563607346494639098622663544169794499341820708869634133098266349078130566450274441981118310140065613698518049 : Int) * 6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625 := rfl
  have hBridge19 : (q11EdgeS000G037082P05LogP4 * (q11EdgeS000G037082P05LogY ^ 2)) = q11EdgeS000G037082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 4 q11EdgeS000G037082P05LogP4 q11EdgeS000G037082P05LogP5 q11EdgeS000G037082P05LogP4_exact hBridge19
theorem q11EdgeS000G037082P05LogP6_exact : (q11EdgeS000G037082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P05LogP6 := by
  have hBridge1 : q11EdgeS000G037082P05LogP6 = N3.frac (2024396425827877031146446810512367171153427095327376049955727709955365969484903160643117672223449915590546023218866050856755377942408641) (34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625) := rfl
  have hBridge2 : q11EdgeS000G037082P05LogP5 = N3.frac (56917563607346494639098622663544169794499341820708869634133098266349078130566450274441981118310140065613698518049) (6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625) := rfl
  have hBridge3 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hInt4 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge8 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge10 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge9.trans hBridge8
  have hInt11 : (6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56917563607346494639098622663544169794499341820708869634133098266349078130566450274441981118310140065613698518049 : Int) * (35567165871565574843809 : Int) * (34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625 : Int) = (2024396425827877031146446810512367171153427095327376049955727709955365969484903160643117672223449915590546023218866050856755377942408641 : Int) * 6020665910656336282032219675325987505736799874962172822292224893684910405997742137561594616446250767098921610436291025390625 * 5700709436928350508101025 := rfl
  have hBridge15 : (q11EdgeS000G037082P05LogP5 * (q11EdgeS000G037082P05LogY ^ 2)) = N3.frac (2024396425827877031146446810512367171153427095327376049955727709955365969484903160643117672223449915590546023218866050856755377942408641) (34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2024396425827877031146446810512367171153427095327376049955727709955365969484903160643117672223449915590546023218866050856755377942408641 : Int) * 34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625 = (2024396425827877031146446810512367171153427095327376049955727709955365969484903160643117672223449915590546023218866050856755377942408641 : Int) * 34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625 := rfl
  have hBridge19 : (q11EdgeS000G037082P05LogP5 * (q11EdgeS000G037082P05LogY ^ 2)) = q11EdgeS000G037082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05LogY ^ 2) 5 q11EdgeS000G037082P05LogP5 q11EdgeS000G037082P05LogP6 q11EdgeS000G037082P05LogP5_exact hBridge19
def q11EdgeS000G037082P05LogPositive : QI := ⟨((936182050373 : Rat) / 1099511627776), ((936182050375 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P05LogPositive_exact : logPos q11EdgeS000G037082P05LogArgument q11EdgeS000G037082P05LogK = q11EdgeS000G037082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082P05LogArgument q11EdgeS000G037082P05LogK q11EdgeS000G037082P05LogDown q11EdgeS000G037082P05LogUp q11EdgeS000G037082P05LogY q11EdgeS000G037082P05LogH0 q11EdgeS000G037082P05LogP6 q11EdgeS000G037082P05LogPositive
    q11EdgeS000G037082P05LogDown_exact q11EdgeS000G037082P05LogUp_exact q11EdgeS000G037082P05LogY_exact q11EdgeS000G037082P05LogH0_exact q11EdgeS000G037082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P05LogDown = N3.frac (1288104220079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P05LogUp = N3.frac (80506513755) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G037082P05LogY = N3.frac (188592592303) (2387615847855) := rfl
  have hBridge7 : q11EdgeS000G037082P05LogH0 = N3.frac (7373952820355547337803158217894254757088030220503413103780117079710746102606956405935495933386916725850731295902689286020836) (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875) := rfl
  have hBridge8 : q11EdgeS000G037082P05LogP6 = N3.frac (2024396425827877031146446810512367171153427095327376049955727709955365969484903160643117672223449915590546023218866050856755377942408641) (34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288104220079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288104220078 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387615847855 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387615847854 rfl
  have hInt15 : (0 : Int) * 2387615847855 ≤ (188592592303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188592592303 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G037082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188592592303 : Int) * (7373952820355547337803158217894254757088030220503413103780117079710746102606956405935495933386916725850731295902689286020836 : Int) * (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 : Int) = (1390672877910870738582728037453135226569521182856743378901191448571495692896899934916287153881353232032578588122578734879813680911225308 : Int) * 2387615847855 * 7358591668579966566928268492065095840344977624953766782801608203392668273997240390353060086767639826454237523866577919921875 := rfl
  have hBridge21 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0) = N3.frac (1390672877910870738582728037453135226569521182856743378901191448571495692896899934916287153881353232032578588122578734879813680911225308) (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1390672877910870738582728037453135226569521182856743378901191448571495692896899934916287153881353232032578588122578734879813680911225308 : Int) * (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 : Int) = (2781345755821741477165456074906270453139042365713486757802382897142991385793799869832574307762706464065157176245157469759627361822450616 : Int) * 1 * 17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) = N3.frac (2781345755821741477165456074906270453139042365713486757802382897142991385793799869832574307762706464065157176245157469759627361822450616) (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81947911037001004423373849950431463434837890679426751378649867611445733290655936431374445181266600962450730965111699409804272675630718424451748930755140380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188592592303 : Int) * (2024396425827877031146446810512367171153427095327376049955727709955365969484903160643117672223449915590546023218866050856755377942408641 : Int) * (81947911037001004423373849950431463434837890679426751378649867611445733290655936431374445181266600962450730965111699409804272675630718424451748930755140380859375 : Int) = (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223 : Int) * 2387615847855 * 34322066973471397453434562133623212130820659738892697717086567428590499776160624185519200695206176677738162920496636372333328954189053918027587890625 := rfl
  have hBridge31 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) = N3.frac (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223) (81947911037001004423373849950431463434837890679426751378649867611445733290655936431374445181266600962450730965111699409804272675630718424451748930755140380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387615847855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188592592303 : Int) * (188592592303 : Int) * (5700709436928350508101025 : Int) = (35567165871565574843809 : Int) * 2387615847855 * 2387615847855 := rfl
  have hBridge36 : (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) = N3.frac (35567165871565574843809) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G037082P05LogY ^ 2) = (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogY) := pow_two q11EdgeS000G037082P05LogY
  have hBridge38 : (q11EdgeS000G037082P05LogY ^ 2) = N3.frac (35567165871565574843809) (5700709436928350508101025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5700709436928350508101025 - (35567165871565574843809 : Int) * 1) * (5700709436928350508101025 : Int) = (5665142271056784933257216 : Int) * 1 * 5700709436928350508101025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2)) = N3.frac (5665142271056784933257216) (5700709436928350508101025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81947911037001004423373849950431463434837890679426751378649867611445733290655936431374445181266600962450730965111699409804272675630718424451748930755140380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5700709436928350508101025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81436631699415297733292387288321549448830548036655828297776231446186315317702330070199273460661755375204775760076407243196226660192137701760133444403200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5665142271056784933257216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223 : Int) * 5700709436928350508101025 * (81436631699415297733292387288321549448830548036655828297776231446186315317702330070199273460661755375204775760076407243196226660192137701760133444403200000000000 : Int) = (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223 : Int) * 81947911037001004423373849950431463434837890679426751378649867611445733290655936431374445181266600962450730965111699409804272675630718424451748930755140380859375 * (5665142271056784933257216 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))) = N3.frac (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223) (81436631699415297733292387288321549448830548036655828297776231446186315317702330070199273460661755375204775760076407243196226660192137701760133444403200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81436631699415297733292387288321549448830548036655828297776231446186315317702330070199273460661755375204775760076407243196226660192137701760133444403200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223 : Int) * (40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000 : Int) = (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223 : Int) * 1 * 81436631699415297733292387288321549448830548036655828297776231446186315317702330070199273460661755375204775760076407243196226660192137701760133444403200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2)))) = N3.frac (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223) (40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G037082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G037082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G037082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G037082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((80506513755 : Int) * 1099511627776 - (1288104220079 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G037082P05LogUp - q11EdgeS000G037082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288104220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288104220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288104220079 : Int) = (1 : Int) * 1099511627776 * (1288104220079 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G037082P05LogUp - q11EdgeS000G037082P05LogDown) / q11EdgeS000G037082P05LogDown) = N3.frac (1) (1288104220079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (447901474346784137533108130085768521968568014201607055637769272954024734247362815386096004033639654563626266680420239837579246631056757359680733944217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2781345755821741477165456074906270453139042365713486757802382897142991385793799869832574307762706464065157176245157469759627361822450616 : Int) * 40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000 - (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223 : Int) * 17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125) * (447901474346784137533108130085768521968568014201607055637769272954024734247362815386096004033639654563626266680420239837579246631056757359680733944217600000000000 : Int) = (70905237352781387675183378848580820053160803334224101898060791402719181476205511875908296196665101244273313920300001937602395155992265216907708737437209525210299 : Int) * 17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 * 40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) = N3.frac (70905237352781387675183378848580820053160803334224101898060791402719181476205511875908296196665101244273313920300001937602395155992265216907708737437209525210299) (447901474346784137533108130085768521968568014201607055637769272954024734247362815386096004033639654563626266680420239837579246631056757359680733944217600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G037082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (447901474346784137533108130085768521968568014201607055637769272954024734247362815386096004033639654563626266680420239837579246631056757359680733944217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((70905237352781387675183378848580820053160803334224101898060791402719181476205511875908296196665101244273313920300001937602395155992265216907708737437209525210299 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 447901474346784137533108130085768521968568014201607055637769272954024734247362815386096004033639654563626266680420239837579246631056757359680733944217600000000000) * (4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 : Int) = (3724285951805639495277636403344610782920270632794888307050896263956960405135849406555196492963660432026451442334687093807232193713636895310541855592353875002996854003683 : Int) * 447901474346784137533108130085768521968568014201607055637769272954024734247362815386096004033639654563626266680420239837579246631056757359680733944217600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) + ((q11EdgeS000G037082P05LogK : Rat) * L2.lo)) = N3.frac (3724285951805639495277636403344610782920270632794888307050896263956960405135849406555196492963660432026451442334687093807232193713636895310541855592353875002996854003683) (4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2781345755821741477165456074906270453139042365713486757802382897142991385793799869832574307762706464065157176245157469759627361822450616 : Int) * 40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000 + (381786169795807192187019876022033556448779698450309347704067117203292168610226680688603606440491477447107609638073576867195730845695351845937290223 : Int) * 17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125) * (89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000 : Int) = (14181047470557957394183777321361786898086657614493195010285339641673734190556796860723544236728050104723000946560767661002886554936668704597262807035564029119041 : Int) * 17569490085795296038563991378649086144697107467694992082294797402800908948510680564543072721861478230616799383904255238171689873486328125 * 40718315849707648866646193644160774724415274018327914148888115723093157658851165035099636730330877687602387880038203621598113330096068850880066722201600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) = N3.frac (14181047470557957394183777321361786898086657614493195010285339641673734190556796860723544236728050104723000946560767661002886554936668704597262807035564029119041) (89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288104220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14181047470557957394183777321361786898086657614493195010285339641673734190556796860723544236728050104723000946560767661002886554936668704597262807035564029119041 : Int) * 1288104220079 + (1 : Int) * 89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000) * (89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000 : Int) = (14181047470627501685300114808796173973155658727977057763933562495558448774547456013066209871378442458588084111149253896482802640736467170087910196342444029119041 : Int) * 89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000 * 1288104220079 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) + ((q11EdgeS000G037082P05LogUp - q11EdgeS000G037082P05LogDown) / q11EdgeS000G037082P05LogDown)) = N3.frac (14181047470627501685300114808796173973155658727977057763933562495558448774547456013066209871378442458588084111149253896482802640736467170087910196342444029119041) (89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G037082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14181047470627501685300114808796173973155658727977057763933562495558448774547456013066209871378442458588084111149253896482802640736467170087910196342444029119041 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000) * (4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 : Int) = (3724285951809117236994092425510107208214710070643979668804564126156908349004692545836219714589387715855095999360858062551131063971161220245790112339483439238783833827357 : Int) * 89580294869356827506621626017153704393713602840321411127553854590804946849472563077219200806727930912725253336084047967515849326211351471936146788843520000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) + ((q11EdgeS000G037082P05LogUp - q11EdgeS000G037082P05LogDown) / q11EdgeS000G037082P05LogDown)) + ((q11EdgeS000G037082P05LogK : Rat) * L2.hi)) = N3.frac (3724285951809117236994092425510107208214710070643979668804564126156908349004692545836219714589387715855095999360858062551131063971161220245790112339483439238783833827357) (4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936182050373 : Int) * 4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 ≤ (3724285951805639495277636403344610782920270632794888307050896263956960405135849406555196492963660432026451442334687093807232193713636895310541855592353875002996854003683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2580485069802236859951787488683056021563109854453060845101190435663118872958201824347977313829713910638784139126690112528431344534978368179200154814307823796518029099008 rfl
  have hInt114 : (3724285951805639495277636403344610782920270632794888307050896263956960405135849406555196492963660432026451442334687093807232193713636895310541855592353875002996854003683 : Int) * 1099511627776 < ((936182050373 : Int)+1) * 4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1793552765615576983144971594185777200786187159234508057611400120528528922426200669656866475561298340959128621424288792135428485846435277911432012609692176203481970900991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) + ((q11EdgeS000G037082P05LogK : Rat) * L2.lo))) = N3.frac (936182050373) 1099511627776 := root129_rdn_cert (936182050373 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936182050375 : Int)-1) * 4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 < (3724285951809117236994092425510107208214710070643979668804564126156908349004692545836219714589387715855095999360858062551131063971161220245790112339483439238783833827357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2030264690029484193957939444412509190118640245081313048311424025167470198461528046902144406726840010608571054654776113442574335623921296791369975854003482111187229868031 rfl
  have hInt118 : (3724285951809117236994092425510107208214710070643979668804564126156908349004692545836219714589387715855095999360858062551131063971161220245790112339483439238783833827357 : Int) * 1099511627776 ≤ (936182050375 : Int) * 4374037835417813843096759082868833222349297013687568902712590556191647795384402494004843789391012251597912760550978904663859830381413646090632167424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343773145388329649138819638456324032230656768606255854401166531024177596922874447102699382664172240989341705896202791221285494757492349299262191569996517888812770131968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) + ((q11EdgeS000G037082P05LogUp - q11EdgeS000G037082P05LogDown) / q11EdgeS000G037082P05LogDown)) + ((q11EdgeS000G037082P05LogK : Rat) * L2.hi))) = N3.frac (936182050375) 1099511627776 := root129_rup_cert (936182050375 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G037082P05LogPositive.lo = N3.frac (936182050373) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G037082P05LogPositive.hi = N3.frac (936182050375) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936182050373 : Int) * 1099511627776 = (936182050373 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) + ((q11EdgeS000G037082P05LogK : Rat) * L2.lo))) = q11EdgeS000G037082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936182050375 : Int) * 1099511627776 = (936182050375 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082P05LogY * q11EdgeS000G037082P05LogP6) / ((1 : Rat) - (q11EdgeS000G037082P05LogY ^ 2))))) + ((q11EdgeS000G037082P05LogUp - q11EdgeS000G037082P05LogDown) / q11EdgeS000G037082P05LogDown)) + ((q11EdgeS000G037082P05LogK : Rat) * L2.hi))) = q11EdgeS000G037082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G037082P05LogValue : QI := ⟨((936182050373 : Rat) / 1099511627776), ((936182050375 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082P05LogValue_exact : logI q11EdgeS000G037082P05LogArgument = q11EdgeS000G037082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082P05LogArgument q11EdgeS000G037082P05LogK q11EdgeS000G037082P05LogPositive q11EdgeS000G037082P05LogValue q11EdgeS000G037082P05LogK_exact q11EdgeS000G037082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P05LogArgument = N3.frac (916768864917212035324352551989274653290009) (391271921652978336892480342034338506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391271921652978336892480342034338506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391271921652978336892480342034338506249999 rfl
  have hInt7 : (0 : Int) * 391271921652978336892480342034338506250000 < (916768864917212035324352551989274653290009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916768864917212035324352551989274653290008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P05LogPositive.lo = N3.frac (936182050373) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082P05LogPositive.hi = N3.frac (936182050375) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082P05LogValue.lo = N3.frac (936182050373) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082P05LogValue.hi = N3.frac (936182050375) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936182050373 : Int) * 1099511627776 = (936182050373 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082P05LogPositive.lo = q11EdgeS000G037082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936182050375 : Int) * 1099511627776 = (936182050375 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082P05LogPositive.hi = q11EdgeS000G037082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082P05AtanMagnitude : Rat := ((956594640231033621253 : Rat) / 41177168412500000000)
def q11EdgeS000G037082P05AtanReduced : Rat := ((41177168412500000000 : Rat) / 956594640231033621253)
def q11EdgeS000G037082P05AtanRatio : Rat := ((41177168412500000000 : Rat) / 956594640231033621253)
def q11EdgeS000G037082P05AtanDown : Rat := ((47329112629 : Rat) / 1099511627776)
def q11EdgeS000G037082P05AtanUp : Rat := ((23664556315 : Rat) / 549755813888)
def q11EdgeS000G037082P05AtanIndex : Nat := 0
theorem q11EdgeS000G037082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082P05AtanArgument = q11EdgeS000G037082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082P05AtanArgument = N3.frac (956594640231033621253) (41177168412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41177168412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177168412499999999 rfl
  have hInt5 : (0 : Int) * 41177168412500000000 ≤ (956594640231033621253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956594640231033621253 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082P05AtanMagnitude = N3.frac (956594640231033621253) (41177168412500000000) := rfl
  have hInt8 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956594640231033621253 : Int) * 41177168412500000000 = (956594640231033621253 : Int) * 41177168412500000000 := rfl
  have hBridge11 : q11EdgeS000G037082P05AtanArgument = q11EdgeS000G037082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082P05AtanMagnitude = q11EdgeS000G037082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G037082P05AtanMagnitude = N3.frac (956594640231033621253) (41177168412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41177168412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177168412499999999 rfl
  have hInt5 : (1 : Int) * 41177168412500000000 < (956594640231033621253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915417471818533621252 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (41177168412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 41177168412500000000 * (956594640231033621253 : Int) = (41177168412500000000 : Int) * 1 * (956594640231033621253 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082P05AtanMagnitude) = N3.frac (41177168412500000000) (956594640231033621253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082P05AtanReduced = N3.frac (41177168412500000000) (956594640231033621253) := rfl
  have hInt14 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (41177168412500000000 : Int) * 956594640231033621253 = (41177168412500000000 : Int) * 956594640231033621253 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082P05AtanMagnitude) = q11EdgeS000G037082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082P05AtanIndex_exact : atIdx q11EdgeS000G037082P05AtanReduced = q11EdgeS000G037082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G037082P05AtanReduced = N3.frac (41177168412500000000) (956594640231033621253) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (956594640231033621253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956594640231033621252 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (41177168412500000000 : Int) * 8 < (1 : Int) * 956594640231033621253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627177292931033621252 rfl
  have hBridge13 : q11EdgeS000G037082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082P05AtanIndex]
theorem q11EdgeS000G037082P05AtanRatio_exact : (q11EdgeS000G037082P05AtanReduced - (q11EdgeS000G037082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082P05AtanReduced * ((q11EdgeS000G037082P05AtanIndex : Rat) / 4)) = q11EdgeS000G037082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G037082P05AtanReduced = N3.frac (41177168412500000000) (956594640231033621253) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((41177168412500000000 : Int) * 1 - (0 : Int) * 956594640231033621253) * (956594640231033621253 : Int) = (41177168412500000000 : Int) * 956594640231033621253 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082P05AtanReduced - ((q11EdgeS000G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (41177168412500000000) (956594640231033621253) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41177168412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956594640231033621253 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082P05AtanReduced * ((q11EdgeS000G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082P05AtanReduced * ((q11EdgeS000G037082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (41177168412500000000 : Int) * 1 * (956594640231033621253 : Int) = (41177168412500000000 : Int) * 956594640231033621253 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P05AtanReduced - ((q11EdgeS000G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P05AtanReduced * ((q11EdgeS000G037082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (41177168412500000000) (956594640231033621253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082P05AtanRatio = N3.frac (41177168412500000000) (956594640231033621253) := rfl
  have hInt35 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (956594640231033621253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (41177168412500000000 : Int) * 956594640231033621253 = (41177168412500000000 : Int) * 956594640231033621253 := rfl
  have hBridge38 : ((q11EdgeS000G037082P05AtanReduced - ((q11EdgeS000G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082P05AtanReduced * ((q11EdgeS000G037082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082P05AtanDown_exact : rdn q11EdgeS000G037082P05AtanRatio = q11EdgeS000G037082P05AtanDown := by
  have hBridge1 : q11EdgeS000G037082P05AtanRatio = N3.frac (41177168412500000000) (956594640231033621253) := rfl
  have hInt2 : 0 < (956594640231033621253 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47329112629 : Int) * 956594640231033621253 ≤ (41177168412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 642039984231034895863 rfl
  have hInt4 : (41177168412500000000 : Int) * 1099511627776 < ((47329112629 : Int)+1) * 956594640231033621253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314554655999998725389 rfl
  have hBridge5 : (rdn q11EdgeS000G037082P05AtanRatio) = N3.frac (47329112629) 1099511627776 := root129_rdn_cert (47329112629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47329112629 : Int) * 1099511627776 = (47329112629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082P05AtanRatio) = q11EdgeS000G037082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082P05AtanUp_exact : rup q11EdgeS000G037082P05AtanRatio = q11EdgeS000G037082P05AtanUp := by
  have hBridge1 : q11EdgeS000G037082P05AtanRatio = N3.frac (41177168412500000000) (956594640231033621253) := rfl
  have hInt2 : 0 < (956594640231033621253 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47329112630 : Int)-1) * 956594640231033621253 < (41177168412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642039984231034895862 rfl
  have hInt4 : (41177168412500000000 : Int) * 1099511627776 ≤ (47329112630 : Int) * 956594640231033621253 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314554655999998725390 rfl
  have hBridge5 : (rup q11EdgeS000G037082P05AtanRatio) = N3.frac (47329112630) 1099511627776 := root129_rup_cert (47329112630 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082P05AtanUp = N3.frac (23664556315) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47329112630 : Int) * 549755813888 = (23664556315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082P05AtanRatio) = q11EdgeS000G037082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082P05AtanH0 : Rat := ((8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G037082P05AtanH1 : Rat := ((2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G037082P05AtanH2 : Rat := ((1222806802318598219365748802009620926644824848913223481624072476689497409293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G037082P05AtanH3 : Rat := ((144480458512037046134125345175292231016028833185295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G037082P05AtanH4 : Rat := ((13278023611640683816143167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G037082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082P05AtanP1 : Rat := ((2240044902248567291641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G037082P05AtanP2 : Rat := ((5017801164089793392950524226837741948472881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G037082P05AtanP3 : Rat := ((11240099918116268405462961503172343301844436811394620206106487721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G037082P05AtanP4 : Rat := ((25178328522340885679341362573090810430273073480620593521026349761261351204447992440161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G037082P05AtanP5 : Rat := ((56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G037082P05AtanP6 : Rat := ((126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G037082P05AtanH6_exact : hsum (-q11EdgeS000G037082P05AtanDown ^ 2) 6 0 = q11EdgeS000G037082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge8 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (-2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082P05AtanH5_exact : hsum (-q11EdgeS000G037082P05AtanDown ^ 2) 5 1 = q11EdgeS000G037082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge8 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (-2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2240044902248567291641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH6)) = q11EdgeS000G037082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P05AtanDown ^ 2) 5 0 q11EdgeS000G037082P05AtanH6 q11EdgeS000G037082P05AtanH5 q11EdgeS000G037082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d216231eb73bb659 : q11EdgeS000G037082P05AtanH4 = N3.frac (13278023611640683816143167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanH4_exact : hsum (-q11EdgeS000G037082P05AtanDown ^ 2) 4 2 = q11EdgeS000G037082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge8 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (-2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P05AtanH4 = N3.frac (13278023611640683816143167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d216231eb73bb659
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2240044902248567291641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2240044902248567291641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH5) = N3.frac (-2240044902248567291641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2240044902248567291641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278023611640683816143167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH5)) = N3.frac (13278023611640683816143167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278023611640683816143167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278023611640683816143167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH5)) = q11EdgeS000G037082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P05AtanDown ^ 2) 4 1 q11EdgeS000G037082P05AtanH5 q11EdgeS000G037082P05AtanH4 q11EdgeS000G037082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1bf59a95eea40a85 : q11EdgeS000G037082P05AtanH3 = N3.frac (144480458512037046134125345175292231016028833185295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanH3_exact : hsum (-q11EdgeS000G037082P05AtanDown ^ 2) 3 3 = q11EdgeS000G037082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge8 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (-2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P05AtanH3 = N3.frac (144480458512037046134125345175292231016028833185295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bf59a95eea40a85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P05AtanH4 = N3.frac (13278023611640683816143167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d216231eb73bb659
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2240044902248567291641 : Int) * (13278023611640683816143167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29743369103191824005636180517112561415498367047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH4) = N3.frac (-29743369103191824005636180517112561415498367047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29743369103191824005636180517112561415498367047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144480458512037046134125345175292231016028833185295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH4)) = N3.frac (144480458512037046134125345175292231016028833185295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144480458512037046134125345175292231016028833185295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144480458512037046134125345175292231016028833185295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH4)) = q11EdgeS000G037082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P05AtanDown ^ 2) 3 2 q11EdgeS000G037082P05AtanH4 q11EdgeS000G037082P05AtanH3 q11EdgeS000G037082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_16d48f4add43ac15 : q11EdgeS000G037082P05AtanH2 = N3.frac (1222806802318598219365748802009620926644824848913223481624072476689497409293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanH2_exact : hsum (-q11EdgeS000G037082P05AtanDown ^ 2) 2 4 = q11EdgeS000G037082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge8 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (-2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P05AtanH2 = N3.frac (1222806802318598219365748802009620926644824848913223481624072476689497409293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16d48f4add43ac15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P05AtanH3 = N3.frac (144480458512037046134125345175292231016028833185295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bf59a95eea40a85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2240044902248567291641 : Int) * (144480458512037046134125345175292231016028833185295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-323642714564424207095273201044320964724298324316091270840124161257619095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH3) = N3.frac (-323642714564424207095273201044320964724298324316091270840124161257619095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-323642714564424207095273201044320964724298324316091270840124161257619095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222806802318598219365748802009620926644824848913223481624072476689497409293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH3)) = N3.frac (1222806802318598219365748802009620926644824848913223481624072476689497409293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222806802318598219365748802009620926644824848913223481624072476689497409293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222806802318598219365748802009620926644824848913223481624072476689497409293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH3)) = q11EdgeS000G037082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P05AtanDown ^ 2) 2 3 q11EdgeS000G037082P05AtanH3 q11EdgeS000G037082P05AtanH2 q11EdgeS000G037082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_844c11fff886d07f : q11EdgeS000G037082P05AtanH1 = N3.frac (2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanH1_exact : hsum (-q11EdgeS000G037082P05AtanDown ^ 2) 1 5 = q11EdgeS000G037082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge8 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (-2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P05AtanH1 = N3.frac (2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_844c11fff886d07f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P05AtanH2 = N3.frac (1222806802318598219365748802009620926644824848913223481624072476689497409293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16d48f4add43ac15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2240044902248567291641 : Int) * (1222806802318598219365748802009620926644824848913223481624072476689497409293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2739142143968647496129048915945648088198727679252167346241871214945082736268391551023447074619813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH2) = N3.frac (-2739142143968647496129048915945648088198727679252167346241871214945082736268391551023447074619813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2739142143968647496129048915945648088198727679252167346241871214945082736268391551023447074619813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH2)) = N3.frac (2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH2)) = q11EdgeS000G037082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P05AtanDown ^ 2) 1 4 q11EdgeS000G037082P05AtanH2 q11EdgeS000G037082P05AtanH1 q11EdgeS000G037082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a34a5302204f7e01 : q11EdgeS000G037082P05AtanH0 = N3.frac (8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanH0_exact : hsum (-q11EdgeS000G037082P05AtanDown ^ 2) 0 6 = q11EdgeS000G037082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge8 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (-2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082P05AtanH0 = N3.frac (8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a34a5302204f7e01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082P05AtanH1 = N3.frac (2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_844c11fff886d07f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2240044902248567291641 : Int) * (2464325884344682497670121021709887044277924995642681781942591185819718700540371443725497763337125467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5520200634705498450506951402970181071545740543055960001899015179185077197024409739589481205122714431775031697358397321347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH1) = N3.frac (-5520200634705498450506951402970181071545740543055960001899015179185077197024409739589481205122714431775031697358397321347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5520200634705498450506951402970181071545740543055960001899015179185077197024409739589481205122714431775031697358397321347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH1)) = N3.frac (8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082P05AtanDown ^ 2)) * q11EdgeS000G037082P05AtanH1)) = q11EdgeS000G037082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082P05AtanDown ^ 2) 0 5 q11EdgeS000G037082P05AtanH1 q11EdgeS000G037082P05AtanH0 q11EdgeS000G037082P05AtanH1_exact hBridge33
theorem q11EdgeS000G037082P05AtanP0_exact : (q11EdgeS000G037082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4433d60a8c66be63 : q11EdgeS000G037082P05AtanP1 = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanP1_exact : (q11EdgeS000G037082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G037082P05AtanP1 = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4433d60a8c66be63
  have hBridge2 : q11EdgeS000G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge10 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2240044902248567291641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P05AtanP0 * (q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2240044902248567291641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2240044902248567291641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P05AtanP0 * (q11EdgeS000G037082P05AtanDown ^ 2)) = q11EdgeS000G037082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05AtanDown ^ 2) 0 q11EdgeS000G037082P05AtanP0 q11EdgeS000G037082P05AtanP1 q11EdgeS000G037082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_467e565c8564440a : q11EdgeS000G037082P05AtanP2 = N3.frac (5017801164089793392950524226837741948472881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanP2_exact : (q11EdgeS000G037082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G037082P05AtanP2 = N3.frac (5017801164089793392950524226837741948472881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_467e565c8564440a
  have hBridge2 : q11EdgeS000G037082P05AtanP1 = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4433d60a8c66be63
  have hBridge3 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge10 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2240044902248567291641 : Int) * (2240044902248567291641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5017801164089793392950524226837741948472881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P05AtanP1 * (q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (5017801164089793392950524226837741948472881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5017801164089793392950524226837741948472881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5017801164089793392950524226837741948472881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P05AtanP1 * (q11EdgeS000G037082P05AtanDown ^ 2)) = q11EdgeS000G037082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05AtanDown ^ 2) 1 q11EdgeS000G037082P05AtanP1 q11EdgeS000G037082P05AtanP2 q11EdgeS000G037082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_91d52548408331b4 : q11EdgeS000G037082P05AtanP3 = N3.frac (11240099918116268405462961503172343301844436811394620206106487721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanP3_exact : (q11EdgeS000G037082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G037082P05AtanP3 = N3.frac (11240099918116268405462961503172343301844436811394620206106487721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91d52548408331b4
  have hBridge2 : q11EdgeS000G037082P05AtanP2 = N3.frac (5017801164089793392950524226837741948472881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_467e565c8564440a
  have hBridge3 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge10 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5017801164089793392950524226837741948472881 : Int) * (2240044902248567291641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11240099918116268405462961503172343301844436811394620206106487721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P05AtanP2 * (q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (11240099918116268405462961503172343301844436811394620206106487721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11240099918116268405462961503172343301844436811394620206106487721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11240099918116268405462961503172343301844436811394620206106487721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P05AtanP2 * (q11EdgeS000G037082P05AtanDown ^ 2)) = q11EdgeS000G037082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05AtanDown ^ 2) 2 q11EdgeS000G037082P05AtanP2 q11EdgeS000G037082P05AtanP3 q11EdgeS000G037082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e7c44fc9a3036c0 : q11EdgeS000G037082P05AtanP4 = N3.frac (25178328522340885679341362573090810430273073480620593521026349761261351204447992440161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanP4_exact : (q11EdgeS000G037082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G037082P05AtanP4 = N3.frac (25178328522340885679341362573090810430273073480620593521026349761261351204447992440161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e7c44fc9a3036c0
  have hBridge2 : q11EdgeS000G037082P05AtanP3 = N3.frac (11240099918116268405462961503172343301844436811394620206106487721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91d52548408331b4
  have hBridge3 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge10 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11240099918116268405462961503172343301844436811394620206106487721 : Int) * (2240044902248567291641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25178328522340885679341362573090810430273073480620593521026349761261351204447992440161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P05AtanP3 * (q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (25178328522340885679341362573090810430273073480620593521026349761261351204447992440161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25178328522340885679341362573090810430273073480620593521026349761261351204447992440161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25178328522340885679341362573090810430273073480620593521026349761261351204447992440161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P05AtanP3 * (q11EdgeS000G037082P05AtanDown ^ 2)) = q11EdgeS000G037082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05AtanDown ^ 2) 3 q11EdgeS000G037082P05AtanP3 q11EdgeS000G037082P05AtanP4 q11EdgeS000G037082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_90cf1789994a8b60 : q11EdgeS000G037082P05AtanP5 = N3.frac (56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanP5_exact : (q11EdgeS000G037082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G037082P05AtanP5 = N3.frac (56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90cf1789994a8b60
  have hBridge2 : q11EdgeS000G037082P05AtanP4 = N3.frac (25178328522340885679341362573090810430273073480620593521026349761261351204447992440161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e7c44fc9a3036c0
  have hBridge3 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge10 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25178328522340885679341362573090810430273073480620593521026349761261351204447992440161 : Int) * (2240044902248567291641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P05AtanP4 * (q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P05AtanP4 * (q11EdgeS000G037082P05AtanDown ^ 2)) = q11EdgeS000G037082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05AtanDown ^ 2) 4 q11EdgeS000G037082P05AtanP4 q11EdgeS000G037082P05AtanP5 q11EdgeS000G037082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e6efd9817806ac04 : q11EdgeS000G037082P05AtanP6 = N3.frac (126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanP6_exact : (q11EdgeS000G037082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G037082P05AtanP6 = N3.frac (126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e6efd9817806ac04
  have hBridge2 : q11EdgeS000G037082P05AtanP5 = N3.frac (56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90cf1789994a8b60
  have hBridge3 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47329112629 : Int) * (47329112629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2240044902248567291641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082P05AtanDown ^ 2) = (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanDown) := pow_two q11EdgeS000G037082P05AtanDown
  have hBridge10 : (q11EdgeS000G037082P05AtanDown ^ 2) = N3.frac (2240044902248567291641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56400586453609403001019041464260757166881410373134288064116146621793878601908406198574938862512462527994201 : Int) * (2240044902248567291641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082P05AtanP5 * (q11EdgeS000G037082P05AtanDown ^ 2)) = N3.frac (126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082P05AtanP5 * (q11EdgeS000G037082P05AtanDown ^ 2)) = q11EdgeS000G037082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082P05AtanDown ^ 2) 5 q11EdgeS000G037082P05AtanP5 q11EdgeS000G037082P05AtanP6 q11EdgeS000G037082P05AtanP5_exact hBridge19
def q11EdgeS000G037082P05AtanSeries : QI := ⟨((6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Rat) / (45045 * 2 ^ 520)), ((6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G037082P05AtanShifted : QI := ⟨((6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Rat) / (45045 * 2 ^ 520)), ((6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G037082P05AtanPositive : QI := ⟨((4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G037082P05AtanValue : QI := ⟨((26247014273 : Rat) / 17179869184), ((839904456737 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2a10de442f181eca : q11EdgeS000G037082P05AtanSeries.lo = N3.frac (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd3225029ba6b01e : q11EdgeS000G037082P05AtanSeries.hi = N3.frac (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanSeries_exact : atser q11EdgeS000G037082P05AtanRatio = q11EdgeS000G037082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082P05AtanRatio q11EdgeS000G037082P05AtanDown q11EdgeS000G037082P05AtanUp q11EdgeS000G037082P05AtanH0 q11EdgeS000G037082P05AtanP6 q11EdgeS000G037082P05AtanSeries
    q11EdgeS000G037082P05AtanDown_exact q11EdgeS000G037082P05AtanUp_exact q11EdgeS000G037082P05AtanH0_exact q11EdgeS000G037082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P05AtanDown = N3.frac (47329112629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082P05AtanUp = N3.frac (23664556315) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082P05AtanH0 = N3.frac (8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a34a5302204f7e01
  have hBridge7 : q11EdgeS000G037082P05AtanP6 = N3.frac (126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e6efd9817806ac04
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47329112629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47329112629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47329112629 : Int) * (8941975626936432764707252979587465963480884831610203511956335655234158933091330329652131667910554871493629459188211667226493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (423215771573047312544315432484091014542290799083857021442992758356706021512366048315549438100476276610806610129911228907254555249680097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanH0) = N3.frac (423215771573047312544315432484091014542290799083857021442992758356706021512366048315549438100476276610806610129911228907254555249680097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47329112629 : Int) * (126339846169237343713433967029798124990173841850081072178103096588523963381248368725092107606663389584131322310806320686723773841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5979552808874368435645901325907588056792957279212120797898519806011916331736575710012405499314759196518256824774852895587042117132612937989 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanP6) = N3.frac (5979552808874368435645901325907588056792957279212120797898519806011916331736575710012405499314759196518256824774852895587042117132612937989) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5979552808874368435645901325907588056792957279212120797898519806011916331736575710012405499314759196518256824774852895587042117132612937989 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5979552808874368435645901325907588056792957279212120797898519806011916331736575710012405499314759196518256824774852895587042117132612937989 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanP6) / (13 : Rat)) = N3.frac (5979552808874368435645901325907588056792957279212120797898519806011916331736575710012405499314759196518256824774852895587042117132612937989) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((423215771573047312544315432484091014542290799083857021442992758356706021512366048315549438100476276610806610129911228907254555249680097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5979552808874368435645901325907588056792957279212120797898519806011916331736575710012405499314759196518256824774852895587042117132612937989 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanH0) - ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanP6) / (13 : Rat))) = N3.frac (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((423215771573047312544315432484091014542290799083857021442992758356706021512366048315549438100476276610806610129911228907254555249680097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5979552808874368435645901325907588056792957279212120797898519806011916331736575710012405499314759196518256824774852895587042117132612937989 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6651274155796190734342696510901091765855859284076667804560575228213681201013043549818590447666649003491091023049744568195153765463951437521067944552027442459821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanH0) + ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanP6) / (13 : Rat))) = N3.frac (6651274155796190734342696510901091765855859284076667804560575228213681201013043549818590447666649003491091023049744568195153765463951437521067944552027442459821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23664556315 : Int) * 1099511627776 - (47329112629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G037082P05AtanUp - q11EdgeS000G037082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6651274155796190734342696510901091765855859284076667804560575228213681201013043549818590447666649003491091023049744568195153765463951437521067944552027442459821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanH0) + ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P05AtanUp - q11EdgeS000G037082P05AtanDown)) = N3.frac (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082P05AtanSeries.lo = N3.frac (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a10de442f181eca
  have hBridge52 : q11EdgeS000G037082P05AtanSeries.hi = N3.frac (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd3225029ba6b01e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanH0) - ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanP6) / (13 : Rat))) = q11EdgeS000G037082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanH0) + ((q11EdgeS000G037082P05AtanDown * q11EdgeS000G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G037082P05AtanUp - q11EdgeS000G037082P05AtanDown)) = q11EdgeS000G037082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b09e75b0e1aa020 : q11EdgeS000G037082P05AtanShifted.lo = N3.frac (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b6ef8887dd7da02 : q11EdgeS000G037082P05AtanShifted.hi = N3.frac (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanShifted_exact : atanS q11EdgeS000G037082P05AtanReduced = q11EdgeS000G037082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082P05AtanReduced q11EdgeS000G037082P05AtanRatio q11EdgeS000G037082P05AtanIndex q11EdgeS000G037082P05AtanSeries q11EdgeS000G037082P05AtanShifted
    q11EdgeS000G037082P05AtanIndex_exact q11EdgeS000G037082P05AtanRatio_exact q11EdgeS000G037082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P05AtanSeries.lo = N3.frac (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a10de442f181eca
  have hBridge5 : q11EdgeS000G037082P05AtanSeries.hi = N3.frac (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd3225029ba6b01e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082P05AtanSeries.lo) = N3.frac (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082P05AtanSeries.hi) = N3.frac (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082P05AtanShifted.lo = N3.frac (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b09e75b0e1aa020
  have hBridge17 : q11EdgeS000G037082P05AtanShifted.hi = N3.frac (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b6ef8887dd7da02
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082P05AtanSeries.lo) = q11EdgeS000G037082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082P05AtanSeries.hi) = q11EdgeS000G037082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ebb1420fe26a3d58 : q11EdgeS000G037082P05AtanPositive.lo = N3.frac (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffc0f1906120feec : q11EdgeS000G037082P05AtanPositive.hi = N3.frac (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082P05AtanPositive_exact : atanP q11EdgeS000G037082P05AtanMagnitude = q11EdgeS000G037082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082P05AtanMagnitude q11EdgeS000G037082P05AtanReduced q11EdgeS000G037082P05AtanShifted q11EdgeS000G037082P05AtanPositive
    q11EdgeS000G037082P05AtanReduced_exact q11EdgeS000G037082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P05AtanMagnitude = N3.frac (956594640231033621253) (41177168412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41177168412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177168412499999999 rfl
  have hInt7 : (1 : Int) * 41177168412500000000 < (956594640231033621253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915417471818533621252 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082P05AtanShifted.lo = N3.frac (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b09e75b0e1aa020
  have hBridge24 : q11EdgeS000G037082P05AtanShifted.hi = N3.frac (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b6ef8887dd7da02
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6651274155936809897791680380963675813071892460319113407896918853704131926259368419793726790024968191903586018890638972307517526792276891585541485363649283437741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P05AtanShifted.hi) = N3.frac (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6651274155796190692904395545401718506829763095537082570985381283273684071576301294156010268732179333105120912798463336323633969774220871102866072823019782196051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P05AtanShifted.lo) = N3.frac (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082P05AtanPositive.lo = N3.frac (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb1420fe26a3d58
  have hBridge46 : q11EdgeS000G037082P05AtanPositive.hi = N3.frac (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffc0f1906120feec
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082P05AtanShifted.hi) = q11EdgeS000G037082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082P05AtanShifted.lo) = q11EdgeS000G037082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082P05AtanValue_exact : atanI q11EdgeS000G037082P05AtanArgument = q11EdgeS000G037082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082P05AtanArgument q11EdgeS000G037082P05AtanMagnitude q11EdgeS000G037082P05AtanPositive q11EdgeS000G037082P05AtanValue
    q11EdgeS000G037082P05AtanMagnitude_exact q11EdgeS000G037082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P05AtanArgument = N3.frac (956594640231033621253) (41177168412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41177168412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177168412499999999 rfl
  have hInt7 : (0 : Int) * 41177168412500000000 ≤ (956594640231033621253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956594640231033621253 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082P05AtanPositive.lo = N3.frac (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb1420fe26a3d58
  have hBridge10 : q11EdgeS000G037082P05AtanPositive.hi = N3.frac (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffc0f1906120feec
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679808913472 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2222132158450644155727472889594524450608195544403833906908904404317977844386326113503802099055720805904166627552266756028758987895047233148991794860679378880112748749737951232 rfl
  have hInt13 : (4505411609014227493107636931197399229253015078786768432917413207169085123527610946294088155977794696861674315950100118464193107061515112402924556020714419427189777983294436807 : Int) * 1099511627776 < ((1679808913472 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 726865440202990054967409708277459625623777274876363161936592789199829092794645192990535927120686249273067186178252111943444838527140917452751875644589459519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G037082P05AtanPositive.lo) = N3.frac (1679808913472) 1099511627776 := root129_rdn_cert (1679808913472 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679808913474 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2222133043687087369732751663821537756787082288653525762609739783285089575323257493339385170430195708885097100195936575290813253811689457708889780594848294585878453218101428223 rfl
  have hInt17 : (4505411609016909591604271354683411031788463699936186009337077434715163535299356649837469818404421997142590851396766143379054105937793592143227229597341151143212908262090312249 : Int) * 1099511627776 ≤ (1679808913474 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 726864554966546840962130934050446319444890530626671306235757410232717361857713813154952855746211346292136713534582292681390572610498692892853889910420543814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G037082P05AtanPositive.hi) = N3.frac (1679808913474) 1099511627776 := root129_rup_cert (1679808913474 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082P05AtanValue.lo = N3.frac (26247014273) (17179869184) := rfl
  have hBridge20 : q11EdgeS000G037082P05AtanValue.hi = N3.frac (839904456737) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679808913472 : Int) * 17179869184 = (26247014273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082P05AtanPositive.lo) = q11EdgeS000G037082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679808913474 : Int) * 549755813888 = (839904456737 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082P05AtanPositive.hi) = q11EdgeS000G037082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082P05 : EV := ⟨⟨((-855042330213 : Rat) / 1099511627776), ((-855042330211 : Rat) / 1099511627776)⟩, ⟨((936182050373 : Rat) / 2199023255552), ((936182050375 : Rat) / 2199023255552)⟩, ⟨((26247014273 : Rat) / 17179869184), ((839904456737 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G037082P05AtU_exact : edge q11EdgeS000G037082P05U q11EdgeS000G037082Y = q11EdgeS000G037082P05 := by
  refine q11Edge082_exact q11EdgeS000G037082P05U q11EdgeS000G037082Y q11EdgeS000G037082P05LogArgument q11EdgeS000G037082P05AtanArgument q11EdgeS000G037082P05LogValue q11EdgeS000G037082P05AtanValue q11EdgeS000G037082P05
    q11EdgeS000G037082P05LogArgument_exact q11EdgeS000G037082P05AtanArgument_exact q11EdgeS000G037082P05LogValue_exact q11EdgeS000G037082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082P05U = N3.frac (956594640231033621253) (625517323223728422500) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (625517323223728422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625517323223728422499 rfl
  have hInt18 : (0 : Int) * 625517323223728422500 ≤ (956594640231033621253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956594640231033621253 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082P05LogValue.lo = N3.frac (936182050373) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082P05LogValue.hi = N3.frac (936182050375) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936182050373 : Int) * (2199023255552 : Int) = (936182050373 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.lo) = N3.frac (936182050373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936182050375 : Int) * (2199023255552 : Int) = (936182050375 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.hi) = N3.frac (936182050375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082P05AtanValue.lo = N3.frac (26247014273) (17179869184) := rfl
  have hBridge37 : q11EdgeS000G037082P05AtanValue.hi = N3.frac (839904456737) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936182050373 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262841205179 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262841205179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956594640231033621253 : Int) * (-1262841205179 : Int) * (1375527140519615931301463326720000 : Int) = (-1208027128337130417260007148069287 : Int) * 625517323223728422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1208027128337130417260007148069287) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67164411158184371645579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (26247014273 : Int) * (67164411158184371645579264 : Int) = (6754860794028826572578125 : Int) * 250206929289491369 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082P05AtanValue.lo) = N3.frac (6754860794028826572578125) (67164411158184371645579264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67164411158184371645579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1208027128337130417260007148069287 : Int) * 67164411158184371645579264 + (6754860794028826572578125 : Int) * 1375527140519615931301463326720000) * (1375527140519615931301463326720000 : Int) = (-1069687579275420049053607148069287 : Int) * 1375527140519615931301463326720000 * 67164411158184371645579264 := rfl
  have hBridge57 : ((q11EdgeS000G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P05AtanValue.lo)) = N3.frac (-1069687579275420049053607148069287) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936182050375 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262841205177 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262841205177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625517323223728422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (956594640231033621253 : Int) * (-1262841205177 : Int) * (1375527140519615931301463326720000 : Int) = (-1208027128335217227979545080826781 : Int) * 625517323223728422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1208027128335217227979545080826781) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (839904456737 : Int) * (2149261157061899892658536448 : Int) = (216155545409179807625078125 : Int) * 250206929289491369 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082P05AtanValue.hi) = N3.frac (216155545409179807625078125) (2149261157061899892658536448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (33549442451697949543938129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1208027128335217227979545080826781 : Int) * 2149261157061899892658536448 + (216155545409179807625078125 : Int) * 1375527140519615931301463326720000) * (33549442451697949543938129920000 : Int) = (-26089940957886393929255977581141 : Int) * 1375527140519615931301463326720000 * 2149261157061899892658536448 := rfl
  have hBridge77 : ((q11EdgeS000G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P05AtanValue.hi)) = N3.frac (-26089940957886393929255977581141) (33549442451697949543938129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375527140519615931301463326720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-855042330213 : Int) * 1375527140519615931301463326720000 ≤ (-1069687579275420049053607148069287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230956774723964997340941189644288 rfl
  have hInt80 : (-1069687579275420049053607148069287 : Int) * 1099511627776 < ((-855042330213 : Int)+1) * 1375527140519615931301463326720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1144570365795650933960522137075711 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P05AtanValue.lo))) = N3.frac (-855042330213) 1099511627776 := root129_rdn_cert (-855042330213 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (33549442451697949543938129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-855042330211 : Int)-1) * 33549442451697949543938129920000 < (-26089940957886393929255977581141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27807380392256787135893113667583 rfl
  have hInt84 : (-26089940957886393929255977581141 : Int) * 1099511627776 ≤ (-855042330211 : Int) * 33549442451697949543938129920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5742062059441162408045016252416 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P05AtanValue.hi))) = N3.frac (-855042330211) 1099511627776 := root129_rup_cert (-855042330211 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082P05.g.lo = N3.frac (-855042330213) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-855042330213 : Int) * 1099511627776 = (-855042330213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P05AtanValue.lo))) = q11EdgeS000G037082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082P05.g.hi = N3.frac (-855042330211) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-855042330211 : Int) * 1099511627776 = (-855042330211 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082P05AtanValue.hi))) = q11EdgeS000G037082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082P05.l.lo = N3.frac (936182050373) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936182050373 : Int) * 2199023255552 = (936182050373 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.lo) = q11EdgeS000G037082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082P05.l.hi = N3.frac (936182050375) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936182050375 : Int) * 2199023255552 = (936182050375 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082P05LogValue.hi) = q11EdgeS000G037082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082P05.a.lo = N3.frac (26247014273) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (26247014273 : Int) * 17179869184 = (26247014273 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS000G037082P05AtanValue.lo = q11EdgeS000G037082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082P05.a.hi = N3.frac (839904456737) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839904456737 : Int) * 549755813888 = (839904456737 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G037082P05AtanValue.hi = q11EdgeS000G037082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082P05_exact : edge (q11EdgeS000G037082X - pinnedEdge 5) q11EdgeS000G037082Y = q11EdgeS000G037082P05 := by
  rw [q11EdgeS000G037082P05U_exact]
  exact q11EdgeS000G037082P05AtU_exact

end Li2Lean.P0.Q11Data
end
