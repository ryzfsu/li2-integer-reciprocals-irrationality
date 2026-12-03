/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082P05U : Rat := ((2714291054478534574093 : Rat) / 3586821054937051722500)
def q11EdgeS004G039082P05LogArgument : Rat := ((21615871663910677488115280466646368906772649 : Rat) / 12865285280139744610777996960640217006250000)
def q11EdgeS004G039082P05AtanArgument : Rat := ((2714291054478534574093 : Rat) / 3774717967675000000000)
theorem q11EdgeS004G039082P05U_exact : q11EdgeS004G039082X - pinnedEdge 5 = q11EdgeS004G039082P05U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (28 : Int) * 7173642109874103445000) * (3586821054937051722500 : Int) = (2714291054478534574093 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 5) = N3.frac (2714291054478534574093) (3586821054937051722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P05U = N3.frac (2714291054478534574093) (3586821054937051722500) := rfl
  have hInt9 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2714291054478534574093 : Int) * 3586821054937051722500 = (2714291054478534574093 : Int) * 3586821054937051722500 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 5) = q11EdgeS004G039082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P05LogArgument_exact : q11EdgeS004G039082P05U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P05LogArgument := by
  have hBridge1 : q11EdgeS004G039082P05U = N3.frac (2714291054478534574093) (3586821054937051722500) := rfl
  have hInt2 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2714291054478534574093 : Int) * (2714291054478534574093 : Int) * (12865285280139744610777996960640217006250000 : Int) = (7367375928422195143209655466646368906772649 : Int) * 3586821054937051722500 * 3586821054937051722500 := rfl
  have hBridge6 : (q11EdgeS004G039082P05U * q11EdgeS004G039082P05U) = N3.frac (7367375928422195143209655466646368906772649) (12865285280139744610777996960640217006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05U ^ 2) = (q11EdgeS004G039082P05U * q11EdgeS004G039082P05U) := pow_two q11EdgeS004G039082P05U
  have hBridge8 : (q11EdgeS004G039082P05U ^ 2) = N3.frac (7367375928422195143209655466646368906772649) (12865285280139744610777996960640217006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7367375928422195143209655466646368906772649 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 12865285280139744610777996960640217006250000) * (12865285280139744610777996960640217006250000 : Int) = (21615871663910677488115280466646368906772649 : Int) * 12865285280139744610777996960640217006250000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P05U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (21615871663910677488115280466646368906772649) (12865285280139744610777996960640217006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P05LogArgument = N3.frac (21615871663910677488115280466646368906772649) (12865285280139744610777996960640217006250000) := rfl
  have hInt23 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21615871663910677488115280466646368906772649 : Int) * 12865285280139744610777996960640217006250000 = (21615871663910677488115280466646368906772649 : Int) * 12865285280139744610777996960640217006250000 := rfl
  have hBridge26 : ((q11EdgeS004G039082P05U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P05AtanArgument_exact : q11EdgeS004G039082P05U / q11EdgeS004G039082Y = q11EdgeS004G039082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P05U = N3.frac (2714291054478534574093) (3586821054937051722500) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2714291054478534574093 : Int) * 1434728421974820689 * (3774717967675000000000 : Int) = (2714291054478534574093 : Int) * 3586821054937051722500 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P05U / q11EdgeS004G039082Y) = N3.frac (2714291054478534574093) (3774717967675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P05AtanArgument = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hInt10 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2714291054478534574093 : Int) * 3774717967675000000000 = (2714291054478534574093 : Int) * 3774717967675000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P05U / q11EdgeS004G039082Y) = q11EdgeS004G039082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P05LogK : Int := 1
def q11EdgeS004G039082P05LogDown : Rat := ((923683452075 : Rat) / 1099511627776)
def q11EdgeS004G039082P05LogUp : Rat := ((230920863019 : Rat) / 274877906944)
def q11EdgeS004G039082P05LogY : Rat := ((-175828175701 : Rat) / 2023195079851)
theorem q11EdgeS004G039082P05LogK_exact : logRed q11EdgeS004G039082P05LogArgument = q11EdgeS004G039082P05LogK := by
  have hBridge1 : q11EdgeS004G039082P05LogArgument = N3.frac (21615871663910677488115280466646368906772649) (12865285280139744610777996960640217006250000) := rfl
  have hInt2 : (12865285280139744610777996960640217006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (56249197273076192798979279012044564329849 : Int) * 21615871663910677488115280466646368906772649 + (-94508236931968166170284422524605566045134 : Int) * 12865285280139744610777996960640217006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P05LogArgument.num = (21615871663910677488115280466646368906772649 : Int) ∧ q11EdgeS004G039082P05LogArgument.den = (12865285280139744610777996960640217006250000 : Nat) := N3.canonical hInt2 (56249197273076192798979279012044564329849) (-94508236931968166170284422524605566045134) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 21615871663910677488115280466646368906772649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21615871663910677488115280466646368906772649 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21615871663910677488115280466646368906772649 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 12865285280139744610777996960640217006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (12865285280139744610777996960640217006250000 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 12865285280139744610777996960640217006250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21615871663910677488115280466646368906772649 : Int) * 1 * (12865285280139744610777996960640217006250000 : Int) = (21615871663910677488115280466646368906772649 : Int) * 12865285280139744610777996960640217006250000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P05LogArgument / pow2z (0 : Int)) = N3.frac (21615871663910677488115280466646368906772649) (12865285280139744610777996960640217006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12865285280139744610777996960640217006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12865285280139744610777996960640217006249999 rfl
  have hInt41 : (4 : Int) * 12865285280139744610777996960640217006250000 < (21615871663910677488115280466646368906772649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13386473871173054021233853557378238695317946 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G039082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (143 : Int) - 143 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21615871663910677488115280466646368906772649 : Int) - (Nat.log2 12865285280139744610777996960640217006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G039082P05LogArgument (0) he hBridge42
theorem q11EdgeS004G039082P05LogDown_exact : rdn (q11EdgeS004G039082P05LogArgument / pow2z q11EdgeS004G039082P05LogK) = q11EdgeS004G039082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogArgument = N3.frac (21615871663910677488115280466646368906772649) (12865285280139744610777996960640217006250000) := rfl
  have hInt10 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25730570560279489221555993921280434012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21615871663910677488115280466646368906772649 : Int) * 1 * (25730570560279489221555993921280434012500000 : Int) = (21615871663910677488115280466646368906772649 : Int) * 12865285280139744610777996960640217006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P05LogArgument / pow2z q11EdgeS004G039082P05LogK) = N3.frac (21615871663910677488115280466646368906772649) (25730570560279489221555993921280434012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25730570560279489221555993921280434012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (923683452075 : Int) * 25730570560279489221555993921280434012500000 ≤ (21615871663910677488115280466646368906772649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5217117839995952105098859625145191807998624 rfl
  have hInt18 : (21615871663910677488115280466646368906772649 : Int) * 1099511627776 < ((923683452075 : Int)+1) * 25730570560279489221555993921280434012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20513452720283537116457134296135242204501375 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P05LogArgument / pow2z q11EdgeS004G039082P05LogK)) = N3.frac (923683452075) 1099511627776 := root129_rdn_cert (923683452075 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P05LogDown = N3.frac (923683452075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (923683452075 : Int) * 1099511627776 = (923683452075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P05LogArgument / pow2z q11EdgeS004G039082P05LogK)) = q11EdgeS004G039082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P05LogUp_exact : rup (q11EdgeS004G039082P05LogArgument / pow2z q11EdgeS004G039082P05LogK) = q11EdgeS004G039082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogArgument = N3.frac (21615871663910677488115280466646368906772649) (12865285280139744610777996960640217006250000) := rfl
  have hInt10 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25730570560279489221555993921280434012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21615871663910677488115280466646368906772649 : Int) * 1 * (25730570560279489221555993921280434012500000 : Int) = (21615871663910677488115280466646368906772649 : Int) * 12865285280139744610777996960640217006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P05LogArgument / pow2z q11EdgeS004G039082P05LogK) = N3.frac (21615871663910677488115280466646368906772649) (25730570560279489221555993921280434012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25730570560279489221555993921280434012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((923683452076 : Int)-1) * 25730570560279489221555993921280434012500000 < (21615871663910677488115280466646368906772649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5217117839995952105098859625145191807998623 rfl
  have hInt18 : (21615871663910677488115280466646368906772649 : Int) * 1099511627776 ≤ (923683452076 : Int) * 25730570560279489221555993921280434012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20513452720283537116457134296135242204501376 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P05LogArgument / pow2z q11EdgeS004G039082P05LogK)) = N3.frac (923683452076) 1099511627776 := root129_rup_cert (923683452076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P05LogUp = N3.frac (230920863019) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (923683452076 : Int) * 274877906944 = (230920863019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P05LogArgument / pow2z q11EdgeS004G039082P05LogK)) = q11EdgeS004G039082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P05LogY_exact : logCoordinate q11EdgeS004G039082P05LogDown = q11EdgeS004G039082P05LogY := by
  have hBridge1 : q11EdgeS004G039082P05LogDown = N3.frac (923683452075) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((923683452075 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-175828175701 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P05LogDown - (1 : Rat)) = N3.frac (-175828175701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((923683452075 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2023195079851 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P05LogDown + (1 : Rat)) = N3.frac (2023195079851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175828175701 : Int) * 1099511627776 * (2023195079851 : Int) = (-175828175701 : Int) * 1099511627776 * (2023195079851 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P05LogDown - (1 : Rat)) / (q11EdgeS004G039082P05LogDown + (1 : Rat))) = N3.frac (-175828175701) (2023195079851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P05LogDown = ((q11EdgeS004G039082P05LogDown - (1 : Rat)) / (q11EdgeS004G039082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P05LogDown = N3.frac (-175828175701) (2023195079851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt23 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175828175701 : Int) * 2023195079851 = (-175828175701 : Int) * 2023195079851 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P05LogDown = q11EdgeS004G039082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P05LogH0 : Rat := ((3991882956736048865050042516087449755249726274668970700667521201274339902230267717926254217401236346405925563905221033803021708 : Rat) / 3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465)
def q11EdgeS004G039082P05LogH1 : Rat := ((325730409647312044845726498327251810229779788566845116337309060017508837343993115051571015759284023043 : Rat) / 972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465)
def q11EdgeS004G039082P05LogH2 : Rat := ((47787046926950807962923190868381189193040713895870495833872084432732630574688 : Rat) / 237645612217444386393046469560688202221233697224877605521200352429905435772465)
def q11EdgeS004G039082P05LogH3 : Rat := ((1668574587227693007184950720805184998099300872709439 : Rat) / 11611391687274357100153897062016128623034425538649893)
def q11EdgeS004G039082P05LogH4 : Rat := ((45304741568799312469576820 : Rat) / 405238514782196132352037899)
def q11EdgeS004G039082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P05LogP1 : Rat := ((30915547370341726841401 : Rat) / 4093318331133294266182201)
def q11EdgeS004G039082P05LogP2 : Rat := ((955771069207843261605982962564873904207642801 : Rat) / 16755254959991857287379360839850113453152129204401)
def q11EdgeS004G039082P05LogP3 : Rat := ((29548185765297239358297921403551390176009338115191712188029386404201 : Rat) / 68584592270546720459753670868885484046532091551191228144646566357837066601)
def q11EdgeS004G039082P05LogP4 : Rat := ((913498336734703913702392807247846098016548699291386107341613944830698339319845740807125601 : Rat) / 280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801)
def q11EdgeS004G039082P05LogP5 : Rat := ((28241301102050116868228134371348536951256862223690490472515711025055003609675554596212260558935801333983613807001 : Rat) / 1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001)
def q11EdgeS004G039082P05LogP6 : Rat := ((873095282020514402776401102927133375386980843439302436246321135686932498881385316806046444639128986689034745649924515764327864550448401 : Rat) / 4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201)
theorem q11EdgeS004G039082P05LogH6_exact : hsum (q11EdgeS004G039082P05LogY ^ 2) 6 0 = q11EdgeS004G039082P05LogH6 := by
  have hBridge1 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt2 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge6 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge8 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P05LogH5_exact : hsum (q11EdgeS004G039082P05LogY ^ 2) 5 1 = q11EdgeS004G039082P05LogH5 := by
  have hBridge1 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt2 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge6 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge8 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30915547370341726841401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4093318331133294266182201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH6)) = q11EdgeS004G039082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 5 0 q11EdgeS004G039082P05LogH6 q11EdgeS004G039082P05LogH5 q11EdgeS004G039082P05LogH6_exact hBridge32
theorem q11EdgeS004G039082P05LogH4_exact : hsum (q11EdgeS004G039082P05LogY ^ 2) 4 2 = q11EdgeS004G039082P05LogH4 := by
  have hBridge1 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt2 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge6 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge8 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogH4 = N3.frac (45304741568799312469576820) (405238514782196132352037899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45026501642466236928004211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30915547370341726841401 : Int) * (1 : Int) * (45026501642466236928004211 : Int) = (30915547370341726841401 : Int) * 4093318331133294266182201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH5) = N3.frac (30915547370341726841401) (45026501642466236928004211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45026501642466236928004211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (405238514782196132352037899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45026501642466236928004211 + (30915547370341726841401 : Int) * 9) * (405238514782196132352037899 : Int) = (45304741568799312469576820 : Int) * 9 * 45026501642466236928004211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH5)) = N3.frac (45304741568799312469576820) (405238514782196132352037899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405238514782196132352037899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (405238514782196132352037899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45304741568799312469576820 : Int) * 405238514782196132352037899 = (45304741568799312469576820 : Int) * 405238514782196132352037899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH5)) = q11EdgeS004G039082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 4 1 q11EdgeS004G039082P05LogH5 q11EdgeS004G039082P05LogH4 q11EdgeS004G039082P05LogH5_exact hBridge32
theorem q11EdgeS004G039082P05LogH3_exact : hsum (q11EdgeS004G039082P05LogY ^ 2) 3 3 = q11EdgeS004G039082P05LogH3 := by
  have hBridge1 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt2 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge6 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge8 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogH3 = N3.frac (1668574587227693007184950720805184998099300872709439) (11611391687274357100153897062016128623034425538649893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P05LogH4 = N3.frac (45304741568799312469576820) (405238514782196132352037899) := rfl
  have hInt19 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (405238514782196132352037899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1658770241039193871450556723145161231862060791235699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30915547370341726841401 : Int) * (45304741568799312469576820 : Int) * (1658770241039193871450556723145161231862060791235699 : Int) = (1400620884071305104913428237146252319605725924820 : Int) * 4093318331133294266182201 * 405238514782196132352037899 := rfl
  have hBridge23 : ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH4) = N3.frac (1400620884071305104913428237146252319605725924820) (1658770241039193871450556723145161231862060791235699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1658770241039193871450556723145161231862060791235699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11611391687274357100153897062016128623034425538649893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1658770241039193871450556723145161231862060791235699 + (1400620884071305104913428237146252319605725924820 : Int) * 7) * (11611391687274357100153897062016128623034425538649893 : Int) = (1668574587227693007184950720805184998099300872709439 : Int) * 7 * 1658770241039193871450556723145161231862060791235699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH4)) = N3.frac (1668574587227693007184950720805184998099300872709439) (11611391687274357100153897062016128623034425538649893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11611391687274357100153897062016128623034425538649893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11611391687274357100153897062016128623034425538649893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1668574587227693007184950720805184998099300872709439 : Int) * 11611391687274357100153897062016128623034425538649893 = (1668574587227693007184950720805184998099300872709439 : Int) * 11611391687274357100153897062016128623034425538649893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH4)) = q11EdgeS004G039082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 3 2 q11EdgeS004G039082P05LogH4 q11EdgeS004G039082P05LogH3 q11EdgeS004G039082P05LogH4_exact hBridge32
theorem q11EdgeS004G039082P05LogH2_exact : hsum (q11EdgeS004G039082P05LogY ^ 2) 2 4 = q11EdgeS004G039082P05LogH2 := by
  have hBridge1 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt2 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge6 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge8 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogH2 = N3.frac (47787046926950807962923190868381189193040713895870495833872084432732630574688) (237645612217444386393046469560688202221233697224877605521200352429905435772465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P05LogH3 = N3.frac (1668574587227693007184950720805184998099300872709439) (11611391687274357100153897062016128623034425538649893) := rfl
  have hInt19 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11611391687274357100153897062016128623034425538649893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47529122443488877278609293912137640444246739444975521104240070485981087154493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30915547370341726841401 : Int) * (1668574587227693007184950720805184998099300872709439 : Int) * (47529122443488877278609293912137640444246739444975521104240070485981087154493 : Int) = (51584896692386136862779391248709749758794890178994945926402789350308684039 : Int) * 4093318331133294266182201 * 11611391687274357100153897062016128623034425538649893 := rfl
  have hBridge23 : ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH3) = N3.frac (51584896692386136862779391248709749758794890178994945926402789350308684039) (47529122443488877278609293912137640444246739444975521104240070485981087154493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47529122443488877278609293912137640444246739444975521104240070485981087154493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237645612217444386393046469560688202221233697224877605521200352429905435772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47529122443488877278609293912137640444246739444975521104240070485981087154493 + (51584896692386136862779391248709749758794890178994945926402789350308684039 : Int) * 5) * (237645612217444386393046469560688202221233697224877605521200352429905435772465 : Int) = (47787046926950807962923190868381189193040713895870495833872084432732630574688 : Int) * 5 * 47529122443488877278609293912137640444246739444975521104240070485981087154493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH3)) = N3.frac (47787046926950807962923190868381189193040713895870495833872084432732630574688) (237645612217444386393046469560688202221233697224877605521200352429905435772465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237645612217444386393046469560688202221233697224877605521200352429905435772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237645612217444386393046469560688202221233697224877605521200352429905435772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47787046926950807962923190868381189193040713895870495833872084432732630574688 : Int) * 237645612217444386393046469560688202221233697224877605521200352429905435772465 = (47787046926950807962923190868381189193040713895870495833872084432732630574688 : Int) * 237645612217444386393046469560688202221233697224877605521200352429905435772465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH3)) = q11EdgeS004G039082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 2 3 q11EdgeS004G039082P05LogH3 q11EdgeS004G039082P05LogH2 q11EdgeS004G039082P05LogH3_exact hBridge32
theorem q11EdgeS004G039082P05LogH1_exact : hsum (q11EdgeS004G039082P05LogY ^ 2) 1 5 = q11EdgeS004G039082P05LogH1 := by
  have hBridge1 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt2 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge6 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge8 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogH1 = N3.frac (325730409647312044845726498327251810229779788566845116337309060017508837343993115051571015759284023043) (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P05LogH2 = N3.frac (47787046926950807962923190868381189193040713895870495833872084432732630574688) (237645612217444386393046469560688202221233697224877605521200352429905435772465) := rfl
  have hInt19 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237645612217444386393046469560688202221233697224877605521200352429905435772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30915547370341726841401 : Int) * (47787046926950807962923190868381189193040713895870495833872084432732630574688 : Int) * (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 : Int) = (1477362712958890749843753374148264750848606414891383560547890030559442056117142891671993929661057888 : Int) * 4093318331133294266182201 * 237645612217444386393046469560688202221233697224877605521200352429905435772465 := rfl
  have hBridge23 : ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH2) = N3.frac (1477362712958890749843753374148264750848606414891383560547890030559442056117142891671993929661057888) (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 + (1477362712958890749843753374148264750848606414891383560547890030559442056117142891671993929661057888 : Int) * 3) * (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 : Int) = (325730409647312044845726498327251810229779788566845116337309060017508837343993115051571015759284023043 : Int) * 3 * 972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH2)) = N3.frac (325730409647312044845726498327251810229779788566845116337309060017508837343993115051571015759284023043) (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (325730409647312044845726498327251810229779788566845116337309060017508837343993115051571015759284023043 : Int) * 972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 = (325730409647312044845726498327251810229779788566845116337309060017508837343993115051571015759284023043 : Int) * 972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH2)) = q11EdgeS004G039082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 1 4 q11EdgeS004G039082P05LogH2 q11EdgeS004G039082P05LogH1 q11EdgeS004G039082P05LogH2_exact hBridge32
theorem q11EdgeS004G039082P05LogH0_exact : hsum (q11EdgeS004G039082P05LogY ^ 2) 0 6 = q11EdgeS004G039082P05LogH0 := by
  have hBridge1 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt2 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge6 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge8 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P05LogH0 = N3.frac (3991882956736048865050042516087449755249726274668970700667521201274339902230267717926254217401236346405925563905221033803021708) (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P05LogH1 = N3.frac (325730409647312044845726498327251810229779788566845116337309060017508837343993115051571015759284023043) (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465) := rfl
  have hInt19 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30915547370341726841401 : Int) * (325730409647312044845726498327251810229779788566845116337309060017508837343993115051571015759284023043 : Int) * (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 : Int) = (10070133909412291339636651664595331679683507509257466712753976737458998497473567766072870371932425886108299369845728490403243 : Int) * 4093318331133294266182201 * 972759140803059462287648234859310636436793546455861198330283509960848185863627916479697065488868895465 := rfl
  have hBridge23 : ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH1) = N3.frac (10070133909412291339636651664595331679683507509257466712753976737458998497473567766072870371932425886108299369845728490403243) (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 + (10070133909412291339636651664595331679683507509257466712753976737458998497473567766072870371932425886108299369845728490403243 : Int) * 1) * (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 : Int) = (3991882956736048865050042516087449755249726274668970700667521201274339902230267717926254217401236346405925563905221033803021708 : Int) * 1 * 3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH1)) = N3.frac (3991882956736048865050042516087449755249726274668970700667521201274339902230267717926254217401236346405925563905221033803021708) (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3991882956736048865050042516087449755249726274668970700667521201274339902230267717926254217401236346405925563905221033803021708 : Int) * 3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 = (3991882956736048865050042516087449755249726274668970700667521201274339902230267717926254217401236346405925563905221033803021708 : Int) * 3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P05LogY ^ 2) * q11EdgeS004G039082P05LogH1)) = q11EdgeS004G039082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 0 5 q11EdgeS004G039082P05LogH1 q11EdgeS004G039082P05LogH0 q11EdgeS004G039082P05LogH1_exact hBridge32
theorem q11EdgeS004G039082P05LogP0_exact : (q11EdgeS004G039082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P05LogP0 := by
  have hBridge1 : q11EdgeS004G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P05LogP1_exact : (q11EdgeS004G039082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P05LogP1 := by
  have hBridge1 : q11EdgeS004G039082P05LogP1 = N3.frac (30915547370341726841401) (4093318331133294266182201) := rfl
  have hBridge2 : q11EdgeS004G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt4 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge8 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge10 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30915547370341726841401 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 1 * 4093318331133294266182201 := rfl
  have hBridge15 : (q11EdgeS004G039082P05LogP0 * (q11EdgeS004G039082P05LogY ^ 2)) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30915547370341726841401 : Int) * 4093318331133294266182201 = (30915547370341726841401 : Int) * 4093318331133294266182201 := rfl
  have hBridge19 : (q11EdgeS004G039082P05LogP0 * (q11EdgeS004G039082P05LogY ^ 2)) = q11EdgeS004G039082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 0 q11EdgeS004G039082P05LogP0 q11EdgeS004G039082P05LogP1 q11EdgeS004G039082P05LogP0_exact hBridge19
theorem q11EdgeS004G039082P05LogP2_exact : (q11EdgeS004G039082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P05LogP2 := by
  have hBridge1 : q11EdgeS004G039082P05LogP2 = N3.frac (955771069207843261605982962564873904207642801) (16755254959991857287379360839850113453152129204401) := rfl
  have hBridge2 : q11EdgeS004G039082P05LogP1 = N3.frac (30915547370341726841401) (4093318331133294266182201) := rfl
  have hBridge3 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt4 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge8 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge10 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge9.trans hBridge8
  have hInt11 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16755254959991857287379360839850113453152129204401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30915547370341726841401 : Int) * (30915547370341726841401 : Int) * (16755254959991857287379360839850113453152129204401 : Int) = (955771069207843261605982962564873904207642801 : Int) * 4093318331133294266182201 * 4093318331133294266182201 := rfl
  have hBridge15 : (q11EdgeS004G039082P05LogP1 * (q11EdgeS004G039082P05LogY ^ 2)) = N3.frac (955771069207843261605982962564873904207642801) (16755254959991857287379360839850113453152129204401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16755254959991857287379360839850113453152129204401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16755254959991857287379360839850113453152129204401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (955771069207843261605982962564873904207642801 : Int) * 16755254959991857287379360839850113453152129204401 = (955771069207843261605982962564873904207642801 : Int) * 16755254959991857287379360839850113453152129204401 := rfl
  have hBridge19 : (q11EdgeS004G039082P05LogP1 * (q11EdgeS004G039082P05LogY ^ 2)) = q11EdgeS004G039082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 1 q11EdgeS004G039082P05LogP1 q11EdgeS004G039082P05LogP2 q11EdgeS004G039082P05LogP1_exact hBridge19
theorem q11EdgeS004G039082P05LogP3_exact : (q11EdgeS004G039082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P05LogP3 := by
  have hBridge1 : q11EdgeS004G039082P05LogP3 = N3.frac (29548185765297239358297921403551390176009338115191712188029386404201) (68584592270546720459753670868885484046532091551191228144646566357837066601) := rfl
  have hBridge2 : q11EdgeS004G039082P05LogP2 = N3.frac (955771069207843261605982962564873904207642801) (16755254959991857287379360839850113453152129204401) := rfl
  have hBridge3 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt4 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge8 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge10 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge9.trans hBridge8
  have hInt11 : (16755254959991857287379360839850113453152129204401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68584592270546720459753670868885484046532091551191228144646566357837066601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (955771069207843261605982962564873904207642801 : Int) * (30915547370341726841401 : Int) * (68584592270546720459753670868885484046532091551191228144646566357837066601 : Int) = (29548185765297239358297921403551390176009338115191712188029386404201 : Int) * 16755254959991857287379360839850113453152129204401 * 4093318331133294266182201 := rfl
  have hBridge15 : (q11EdgeS004G039082P05LogP2 * (q11EdgeS004G039082P05LogY ^ 2)) = N3.frac (29548185765297239358297921403551390176009338115191712188029386404201) (68584592270546720459753670868885484046532091551191228144646566357837066601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68584592270546720459753670868885484046532091551191228144646566357837066601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68584592270546720459753670868885484046532091551191228144646566357837066601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29548185765297239358297921403551390176009338115191712188029386404201 : Int) * 68584592270546720459753670868885484046532091551191228144646566357837066601 = (29548185765297239358297921403551390176009338115191712188029386404201 : Int) * 68584592270546720459753670868885484046532091551191228144646566357837066601 := rfl
  have hBridge19 : (q11EdgeS004G039082P05LogP2 * (q11EdgeS004G039082P05LogY ^ 2)) = q11EdgeS004G039082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 2 q11EdgeS004G039082P05LogP2 q11EdgeS004G039082P05LogP3 q11EdgeS004G039082P05LogP2_exact hBridge19
theorem q11EdgeS004G039082P05LogP4_exact : (q11EdgeS004G039082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P05LogP4 := by
  have hBridge1 : q11EdgeS004G039082P05LogP4 = N3.frac (913498336734703913702392807247846098016548699291386107341613944830698339319845740807125601) (280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801) := rfl
  have hBridge2 : q11EdgeS004G039082P05LogP3 = N3.frac (29548185765297239358297921403551390176009338115191712188029386404201) (68584592270546720459753670868885484046532091551191228144646566357837066601) := rfl
  have hBridge3 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt4 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge8 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge10 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge9.trans hBridge8
  have hInt11 : (68584592270546720459753670868885484046532091551191228144646566357837066601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29548185765297239358297921403551390176009338115191712188029386404201 : Int) * (30915547370341726841401 : Int) * (280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801 : Int) = (913498336734703913702392807247846098016548699291386107341613944830698339319845740807125601 : Int) * 68584592270546720459753670868885484046532091551191228144646566357837066601 * 4093318331133294266182201 := rfl
  have hBridge15 : (q11EdgeS004G039082P05LogP3 * (q11EdgeS004G039082P05LogY ^ 2)) = N3.frac (913498336734703913702392807247846098016548699291386107341613944830698339319845740807125601) (280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (913498336734703913702392807247846098016548699291386107341613944830698339319845740807125601 : Int) * 280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801 = (913498336734703913702392807247846098016548699291386107341613944830698339319845740807125601 : Int) * 280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801 := rfl
  have hBridge19 : (q11EdgeS004G039082P05LogP3 * (q11EdgeS004G039082P05LogY ^ 2)) = q11EdgeS004G039082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 3 q11EdgeS004G039082P05LogP3 q11EdgeS004G039082P05LogP4 q11EdgeS004G039082P05LogP3_exact hBridge19
theorem q11EdgeS004G039082P05LogP5_exact : (q11EdgeS004G039082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P05LogP5 := by
  have hBridge1 : q11EdgeS004G039082P05LogP5 = N3.frac (28241301102050116868228134371348536951256862223690490472515711025055003609675554596212260558935801333983613807001) (1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001) := rfl
  have hBridge2 : q11EdgeS004G039082P05LogP4 = N3.frac (913498336734703913702392807247846098016548699291386107341613944830698339319845740807125601) (280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801) := rfl
  have hBridge3 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt4 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge8 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge10 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge9.trans hBridge8
  have hInt11 : (280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (913498336734703913702392807247846098016548699291386107341613944830698339319845740807125601 : Int) * (30915547370341726841401 : Int) * (1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001 : Int) = (28241301102050116868228134371348536951256862223690490472515711025055003609675554596212260558935801333983613807001 : Int) * 280738568774331735147950428530825580501239118746280288118407939382640169080412097108137681237768801 * 4093318331133294266182201 := rfl
  have hBridge15 : (q11EdgeS004G039082P05LogP4 * (q11EdgeS004G039082P05LogY ^ 2)) = N3.frac (28241301102050116868228134371348536951256862223690490472515711025055003609675554596212260558935801333983613807001) (1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28241301102050116868228134371348536951256862223690490472515711025055003609675554596212260558935801333983613807001 : Int) * 1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001 = (28241301102050116868228134371348536951256862223690490472515711025055003609675554596212260558935801333983613807001 : Int) * 1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001 := rfl
  have hBridge19 : (q11EdgeS004G039082P05LogP4 * (q11EdgeS004G039082P05LogY ^ 2)) = q11EdgeS004G039082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 4 q11EdgeS004G039082P05LogP4 q11EdgeS004G039082P05LogP5 q11EdgeS004G039082P05LogP4_exact hBridge19
theorem q11EdgeS004G039082P05LogP6_exact : (q11EdgeS004G039082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P05LogP6 := by
  have hBridge1 : q11EdgeS004G039082P05LogP6 = N3.frac (873095282020514402776401102927133375386980843439302436246321135686932498881385316806046444639128986689034745649924515764327864550448401) (4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201) := rfl
  have hBridge2 : q11EdgeS004G039082P05LogP5 = N3.frac (28241301102050116868228134371348536951256862223690490472515711025055003609675554596212260558935801333983613807001) (1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001) := rfl
  have hBridge3 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hInt4 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge8 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge10 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge9.trans hBridge8
  have hInt11 : (1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28241301102050116868228134371348536951256862223690490472515711025055003609675554596212260558935801333983613807001 : Int) * (30915547370341726841401 : Int) * (4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201 : Int) = (873095282020514402776401102927133375386980843439302436246321135686932498881385316806046444639128986689034745649924515764327864550448401 : Int) * 1149152329820097135269958402430838217480531823134116373435719256720600549417833809570037906790563902025921288466197779311001 * 4093318331133294266182201 := rfl
  have hBridge15 : (q11EdgeS004G039082P05LogP5 * (q11EdgeS004G039082P05LogY ^ 2)) = N3.frac (873095282020514402776401102927133375386980843439302436246321135686932498881385316806046444639128986689034745649924515764327864550448401) (4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (873095282020514402776401102927133375386980843439302436246321135686932498881385316806046444639128986689034745649924515764327864550448401 : Int) * 4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201 = (873095282020514402776401102927133375386980843439302436246321135686932498881385316806046444639128986689034745649924515764327864550448401 : Int) * 4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201 := rfl
  have hBridge19 : (q11EdgeS004G039082P05LogP5 * (q11EdgeS004G039082P05LogY ^ 2)) = q11EdgeS004G039082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05LogY ^ 2) 5 q11EdgeS004G039082P05LogP5 q11EdgeS004G039082P05LogP6 q11EdgeS004G039082P05LogP5_exact hBridge19
def q11EdgeS004G039082P05LogPositive : QI := ⟨((570531332077 : Rat) / 1099511627776), ((35658208255 : Rat) / 68719476736)⟩
theorem q11EdgeS004G039082P05LogPositive_exact : logPos q11EdgeS004G039082P05LogArgument q11EdgeS004G039082P05LogK = q11EdgeS004G039082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P05LogArgument q11EdgeS004G039082P05LogK q11EdgeS004G039082P05LogDown q11EdgeS004G039082P05LogUp q11EdgeS004G039082P05LogY q11EdgeS004G039082P05LogH0 q11EdgeS004G039082P05LogP6 q11EdgeS004G039082P05LogPositive
    q11EdgeS004G039082P05LogDown_exact q11EdgeS004G039082P05LogUp_exact q11EdgeS004G039082P05LogY_exact q11EdgeS004G039082P05LogH0_exact q11EdgeS004G039082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P05LogDown = N3.frac (923683452075) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082P05LogUp = N3.frac (230920863019) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G039082P05LogY = N3.frac (-175828175701) (2023195079851) := rfl
  have hBridge7 : q11EdgeS004G039082P05LogH0 = N3.frac (3991882956736048865050042516087449755249726274668970700667521201274339902230267717926254217401236346405925563905221033803021708) (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465) := rfl
  have hBridge8 : q11EdgeS004G039082P05LogP6 = N3.frac (873095282020514402776401102927133375386980843439302436246321135686932498881385316806046444639128986689034745649924515764327864550448401) (4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (923683452075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923683452074 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2023195079851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2023195079850 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175828175701 : Int) * 1 < (0 : Int) * 2023195079851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175828175700 rfl
  have hBridge16 : q11EdgeS004G039082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082P05LogY) = N3.frac (175828175701) (2023195079851) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175828175701) (2023195079851))
  have hInt18 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175828175701 : Int) * (3991882956736048865050042516087449755249726274668970700667521201274339902230267717926254217401236346405925563905221033803021708 : Int) * (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 : Int) = (-701885497894813381324540513676144234647058318554651965969789995761807221432138674067805733898016835930488379917854707642758561098941117308 : Int) * 2023195079851 * 3981812822826636573710405864422854423570042767159713233954767224536880903732794150160181347029303920519817264535375305312618465 := rfl
  have hBridge22 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0) = N3.frac (-701885497894813381324540513676144234647058318554651965969789995761807221432138674067805733898016835930488379917854707642758561098941117308) (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-701885497894813381324540513676144234647058318554651965969789995761807221432138674067805733898016835930488379917854707642758561098941117308 : Int) * (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 : Int) = (-1403770995789626762649081027352288469294116637109303931939579991523614442864277348135611467796033671860976759835709415285517122197882234616 : Int) * 1 * 8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) = N3.frac (-1403770995789626762649081027352288469294116637109303931939579991523614442864277348135611467796033671860976759835709415285517122197882234616) (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9516798684298097551816463984726214542261637897528129803082197750951619325157525688192167830390086754052024490727659152995024175251265992461609683140904706793051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175828175701 : Int) * (873095282020514402776401102927133375386980843439302436246321135686932498881385316806046444639128986689034745649924515764327864550448401 : Int) * (9516798684298097551816463984726214542261637897528129803082197750951619325157525688192167830390086754052024490727659152995024175251265992461609683140904706793051 : Int) = (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101 : Int) * 2023195079851 * 4703846296917136952536043825617688370554298434108845435589145323966684408123690012632196417891785314304886754943614868558113926743250565608509693201 := rfl
  have hBridge32 : ((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) = N3.frac (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101) (9516798684298097551816463984726214542261637897528129803082197750951619325157525688192167830390086754052024490727659152995024175251265992461609683140904706793051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2023195079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175828175701 : Int) * (-175828175701 : Int) * (4093318331133294266182201 : Int) = (30915547370341726841401 : Int) * 2023195079851 * 2023195079851 := rfl
  have hBridge37 : (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) = N3.frac (30915547370341726841401) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082P05LogY ^ 2) = (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogY) := pow_two q11EdgeS004G039082P05LogY
  have hBridge39 : (q11EdgeS004G039082P05LogY ^ 2) = N3.frac (30915547370341726841401) (4093318331133294266182201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4093318331133294266182201 - (30915547370341726841401 : Int) * 1) * (4093318331133294266182201 : Int) = (4062402783762952539340800 : Int) * 1 * 4093318331133294266182201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2)) = N3.frac (4062402783762952539340800) (4093318331133294266182201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9516798684298097551816463984726214542261637897528129803082197750951619325157525688192167830390086754052024490727659152995024175251265992461609683140904706793051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4093318331133294266182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9444921293697751689885127970620413626837967183634539066379950994814549443883035801808315876979539019946088515480224499075008543162512897070793852555268771020800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4062402783762952539340800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101 : Int) * 4093318331133294266182201 * (9444921293697751689885127970620413626837967183634539066379950994814549443883035801808315876979539019946088515480224499075008543162512897070793852555268771020800 : Int) = (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101 : Int) * 9516798684298097551816463984726214542261637897528129803082197750951619325157525688192167830390086754052024490727659152995024175251265992461609683140904706793051 * (4062402783762952539340800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))) = N3.frac (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101) (9444921293697751689885127970620413626837967183634539066379950994814549443883035801808315876979539019946088515480224499075008543162512897070793852555268771020800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9444921293697751689885127970620413626837967183634539066379950994814549443883035801808315876979539019946088515480224499075008543162512897070793852555268771020800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101 : Int) * (4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400 : Int) = (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101 : Int) * 1 * 9444921293697751689885127970620413626837967183634539066379950994814549443883035801808315876979539019946088515480224499075008543162512897070793852555268771020800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2)))) = N3.frac (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101) (4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G039082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G039082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((230920863019 : Int) * 1099511627776 - (923683452075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G039082P05LogUp - q11EdgeS004G039082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (923683452075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (923683452075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (923683452075 : Int) = (1 : Int) * 1099511627776 * (923683452075 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082P05LogUp - q11EdgeS004G039082P05LogDown) / q11EdgeS004G039082P05LogDown) = N3.frac (1) (923683452075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1403770995789626762649081027352288469294116637109303931939579991523614442864277348135611467796033671860976759835709415285517122197882234616 : Int) * 4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400 - (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101 : Int) * 8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715) * (363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800 : Int) = (-63363146678472617180328628717413365362923474912707608680584521632819737520911750685275286831884112672977105714253658347380090257993011698956646258290629308161697 : Int) * 8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 * 4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) = N3.frac (-63363146678472617180328628717413365362923474912707608680584521632819737520911750685275286831884112672977105714253658347380090257993011698956646258290629308161697) (363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6935681720874089051448391473176687710442766887091250496971666589743807861127793853180316186212773366316307217521450866973644808039793902153502718417698816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-63363146678472617180328628717413365362923474912707608680584521632819737520911750685275286831884112672977105714253658347380090257993011698956646258290629308161697 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800) * (6935681720874089051448391473176687710442766887091250496971666589743807861127793853180316186212773366316307217521450866973644808039793902153502718417698816000000000000000000000 : Int) = (3598892118206197939246815199243635245325058947591590089316629955724311646581058262532012908539502086821634232856371622932197229108086706839151531449206643152463312967935722147 : Int) * 363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) + ((q11EdgeS004G039082P05LogK : Rat) * L2.lo)) = N3.frac (3598892118206197939246815199243635245325058947591590089316629955724311646581058262532012908539502086821634232856371622932197229108086706839151531449206643152463312967935722147) (6935681720874089051448391473176687710442766887091250496971666589743807861127793853180316186212773366316307217521450866973644808039793902153502718417698816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1403770995789626762649081027352288469294116637109303931939579991523614442864277348135611467796033671860976759835709415285517122197882234616 : Int) * 4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400 + (153514750650817152697770135341922192527803256608166841889195503560431828743043203441655082407175141011161691508228773195197584076346370829362504101 : Int) * 8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715) * (363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800 : Int) = (-63363146678448975908728402875897908762080818895058326979066863939168801413363444183648858178554097790286400742537939446887823026920951271008888917182907482530143 : Int) * 8055984112030472698277781640220615635524141252795181016841376719369012406522147504600673784843593287113039047949577031246216619813572048715 * 4722460646848875844942563985310206813418983591817269533189975497407274721941517900904157938489769509973044257740112249537504271581256448535396926277634385510400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) = N3.frac (-63363146678448975908728402875897908762080818895058326979066863939168801413363444183648858178554097790286400742537939446887823026920951271008888917182907482530143) (363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (923683452075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (121209823269121146686859142289628641544420578856643251351876037766786717863165626123206720421237417422641469281996214404795942970585582179075187774459282561433600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-63363146678448975908728402875897908762080818895058326979066863939168801413363444183648858178554097790286400742537939446887823026920951271008888917182907482530143 : Int) * 923683452075 + (1 : Int) * 363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800) * (121209823269121146686859142289628641544420578856643251351876037766786717863165626123206720421237417422641469281996214404795942970585582179075187774459282561433600 : Int) = (-21121048892685100885067153270025256541389113612587324025914060107282106589836670230420601534454644992583766913398889977298529323687780360714181859254455311671413 : Int) * 363629469807363440060577426868885924633261736569929754055628113300360153589496878369620161263712252267924407845988643214387828911756746537225563323377847684300800 * 923683452075 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) + ((q11EdgeS004G039082P05LogUp - q11EdgeS004G039082P05LogDown) / q11EdgeS004G039082P05LogDown)) = N3.frac (-21121048892685100885067153270025256541389113612587324025914060107282106589836670230420601534454644992583766913398889977298529323687780360714181859254455311671413) (121209823269121146686859142289628641544420578856643251351876037766786717863165626123206720421237417422641469281996214404795942970585582179075187774459282561433600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (121209823269121146686859142289628641544420578856643251351876037766786717863165626123206720421237417422641469281996214404795942970585582179075187774459282561433600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2311893906958029683816130491058895903480922295697083498990555529914602620375931284393438728737591122105435739173816955657881602679931300717834239472566272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21121048892685100885067153270025256541389113612587324025914060107282106589836670230420601534454644992583766913398889977298529323687780360714181859254455311671413 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 121209823269121146686859142289628641544420578856643251351876037766786717863165626123206720421237417422641469281996214404795942970585582179075187774459282561433600) * (2311893906958029683816130491058895903480922295697083498990555529914602620375931284393438728737591122105435739173816955657881602679931300717834239472566272000000000000000000000 : Int) = (1199630706071385860714430637965200187231160240512240606958003563373706423198231732317302963011077382298466504433319328385289565914393842033112820444000151139555308699650359071 : Int) * 121209823269121146686859142289628641544420578856643251351876037766786717863165626123206720421237417422641469281996214404795942970585582179075187774459282561433600 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) + ((q11EdgeS004G039082P05LogUp - q11EdgeS004G039082P05LogDown) / q11EdgeS004G039082P05LogDown)) + ((q11EdgeS004G039082P05LogK : Rat) * L2.hi)) = N3.frac (1199630706071385860714430637965200187231160240512240606958003563373706423198231732317302963011077382298466504433319328385289565914393842033112820444000151139555308699650359071) (2311893906958029683816130491058895903480922295697083498990555529914602620375931284393438728737591122105435739173816955657881602679931300717834239472566272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6935681720874089051448391473176687710442766887091250496971666589743807861127793853180316186212773366316307217521450866973644808039793902153502718417698816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (570531332077 : Int) * 6935681720874089051448391473176687710442766887091250496971666589743807861127793853180316186212773366316307217521450866973644808039793902153502718417698816000000000000000000000 ≤ (3598892118206197939246815199243635245325058947591590089316629955724311646581058262532012908539502086821634232856371622932197229108086706839151531449206643152463312967935722147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6719578076550361733763098373413602147824892063743836111830142457869740782049507782094179840853694200311427687174967474110649461483107280150105290891980553496735552386023555072 rfl
  have hInt115 : (3598892118206197939246815199243635245325058947591590089316629955724311646581058262532012908539502086821634232856371622932197229108086706839151531449206643152463312967935722147 : Int) * 1099511627776 < ((570531332077 : Int)+1) * 6935681720874089051448391473176687710442766887091250496971666589743807861127793853180316186212773366316307217521450866973644808039793902153502718417698816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216103644323727317685293099763085562617874823347414385141524131874067079078286071086136345359079166004879530346483392862995346556686622003397427525718262503264447613976444927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) + ((q11EdgeS004G039082P05LogK : Rat) * L2.lo))) = N3.frac (570531332077) 1099511627776 := root129_rdn_cert (570531332077 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2311893906958029683816130491058895903480922295697083498990555529914602620375931284393438728737591122105435739173816955657881602679931300717834239472566272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((570531332080 : Int)-1) * 2311893906958029683816130491058895903480922295697083498990555529914602620375931284393438728737591122105435739173816955657881602679931300717834239472566272000000000000000000000 < (1199630706071385860714430637965200187231160240512240606958003563373706423198231732317302963011077382298466504433319328385289565914393842033112820444000151139555308699650359071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533311517474323871043123248266156107157551254988831313834357452010476489896103956331409994025359200519864573305145739394997843425388940437899691475439321134740184218097156095 rfl
  have hInt119 : (1199630706071385860714430637965200187231160240512240606958003563373706423198231732317302963011077382298466504433319328385289565914393842033112820444000151139555308699650359071 : Int) * 1099511627776 ≤ (570531332080 : Int) * 2311893906958029683816130491058895903480922295697083498990555529914602620375931284393438728737591122105435739173816955657881602679931300717834239472566272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1778582389483705812773007242792739796323371040708252185156198077904126130479827328062028734712231921585571165868671216262883759254542360279934547997126950865259815781902843904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) + ((q11EdgeS004G039082P05LogUp - q11EdgeS004G039082P05LogDown) / q11EdgeS004G039082P05LogDown)) + ((q11EdgeS004G039082P05LogK : Rat) * L2.hi))) = N3.frac (570531332080) 1099511627776 := root129_rup_cert (570531332080 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082P05LogPositive.lo = N3.frac (570531332077) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G039082P05LogPositive.hi = N3.frac (35658208255) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (570531332077 : Int) * 1099511627776 = (570531332077 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) + ((q11EdgeS004G039082P05LogK : Rat) * L2.lo))) = q11EdgeS004G039082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (570531332080 : Int) * 68719476736 = (35658208255 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082P05LogY * q11EdgeS004G039082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P05LogY) * q11EdgeS004G039082P05LogP6) / ((1 : Rat) - (q11EdgeS004G039082P05LogY ^ 2))))) + ((q11EdgeS004G039082P05LogUp - q11EdgeS004G039082P05LogDown) / q11EdgeS004G039082P05LogDown)) + ((q11EdgeS004G039082P05LogK : Rat) * L2.hi))) = q11EdgeS004G039082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082P05LogValue : QI := ⟨((570531332077 : Rat) / 1099511627776), ((35658208255 : Rat) / 68719476736)⟩
theorem q11EdgeS004G039082P05LogValue_exact : logI q11EdgeS004G039082P05LogArgument = q11EdgeS004G039082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P05LogArgument q11EdgeS004G039082P05LogK q11EdgeS004G039082P05LogPositive q11EdgeS004G039082P05LogValue q11EdgeS004G039082P05LogK_exact q11EdgeS004G039082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P05LogArgument = N3.frac (21615871663910677488115280466646368906772649) (12865285280139744610777996960640217006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12865285280139744610777996960640217006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12865285280139744610777996960640217006249999 rfl
  have hInt7 : (0 : Int) * 12865285280139744610777996960640217006250000 < (21615871663910677488115280466646368906772649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21615871663910677488115280466646368906772648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P05LogPositive.lo = N3.frac (570531332077) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082P05LogPositive.hi = N3.frac (35658208255) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G039082P05LogValue.lo = N3.frac (570531332077) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082P05LogValue.hi = N3.frac (35658208255) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (570531332077 : Int) * 1099511627776 = (570531332077 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082P05LogPositive.lo = q11EdgeS004G039082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35658208255 : Int) * 68719476736 = (35658208255 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G039082P05LogPositive.hi = q11EdgeS004G039082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P05AtanMagnitude : Rat := ((2714291054478534574093 : Rat) / 3774717967675000000000)
def q11EdgeS004G039082P05AtanReduced : Rat := ((2714291054478534574093 : Rat) / 3774717967675000000000)
def q11EdgeS004G039082P05AtanRatio : Rat := ((-466989685110861703628 : Rat) / 23241745034135603722279)
def q11EdgeS004G039082P05AtanDown : Rat := ((-11046085139 : Rat) / 549755813888)
def q11EdgeS004G039082P05AtanUp : Rat := ((-22092170277 : Rat) / 1099511627776)
def q11EdgeS004G039082P05AtanIndex : Nat := 3
theorem q11EdgeS004G039082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P05AtanArgument = q11EdgeS004G039082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P05AtanArgument = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt5 : (0 : Int) * 3774717967675000000000 ≤ (2714291054478534574093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2714291054478534574093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P05AtanMagnitude = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hInt8 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2714291054478534574093 : Int) * 3774717967675000000000 = (2714291054478534574093 : Int) * 3774717967675000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P05AtanArgument = q11EdgeS004G039082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P05AtanMagnitude = q11EdgeS004G039082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P05AtanMagnitude = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (2714291054478534574093 : Int) * 1 ≤ (1 : Int) * 3774717967675000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1060426913196465425907 rfl
  have hBridge6 : q11EdgeS004G039082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P05AtanReduced = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hInt8 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2714291054478534574093 : Int) * 3774717967675000000000 = (2714291054478534574093 : Int) * 3774717967675000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P05AtanMagnitude = q11EdgeS004G039082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P05AtanIndex_exact : atIdx q11EdgeS004G039082P05AtanReduced = q11EdgeS004G039082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P05AtanReduced = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt12 : (1 : Int) * 3774717967675000000000 ≤ (2714291054478534574093 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17939610468153276592744 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt24 : (3 : Int) * 3774717967675000000000 ≤ (2714291054478534574093 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10390174532803276592744 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt36 : (5 : Int) * 3774717967675000000000 ≤ (2714291054478534574093 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2840738597453276592744 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G039082P05AtanIndex]
theorem q11EdgeS004G039082P05AtanRatio_exact : (q11EdgeS004G039082P05AtanReduced - (q11EdgeS004G039082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P05AtanReduced * ((q11EdgeS004G039082P05AtanIndex : Rat) / 4)) = q11EdgeS004G039082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P05AtanReduced = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G039082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G039082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2714291054478534574093 : Int) * 4 - (3 : Int) * 3774717967675000000000) * (3774717967675000000000 : Int) = (-116747421277715425907 : Int) * 3774717967675000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082P05AtanReduced - ((q11EdgeS004G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-116747421277715425907) (3774717967675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15098871870700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2714291054478534574093 : Int) * (3 : Int) * (15098871870700000000000 : Int) = (8142873163435603722279 : Int) * 3774717967675000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082P05AtanReduced * ((q11EdgeS004G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (8142873163435603722279) (15098871870700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15098871870700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15098871870700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15098871870700000000000 + (8142873163435603722279 : Int) * 1) * (15098871870700000000000 : Int) = (23241745034135603722279 : Int) * 1 * 15098871870700000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P05AtanReduced * ((q11EdgeS004G039082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23241745034135603722279) (15098871870700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15098871870700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23241745034135603722279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23241745034135603722279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-116747421277715425907 : Int) * 15098871870700000000000 * (23241745034135603722279 : Int) = (-466989685110861703628 : Int) * 3774717967675000000000 * (23241745034135603722279 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P05AtanReduced - ((q11EdgeS004G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P05AtanReduced * ((q11EdgeS004G039082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-466989685110861703628) (23241745034135603722279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P05AtanRatio = N3.frac (-466989685110861703628) (23241745034135603722279) := rfl
  have hInt35 : (23241745034135603722279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23241745034135603722279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-466989685110861703628 : Int) * 23241745034135603722279 = (-466989685110861703628 : Int) * 23241745034135603722279 := rfl
  have hBridge38 : ((q11EdgeS004G039082P05AtanReduced - ((q11EdgeS004G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P05AtanReduced * ((q11EdgeS004G039082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P05AtanDown_exact : rdn q11EdgeS004G039082P05AtanRatio = q11EdgeS004G039082P05AtanDown := by
  have hBridge1 : q11EdgeS004G039082P05AtanRatio = N3.frac (-466989685110861703628) (23241745034135603722279) := rfl
  have hInt2 : 0 < (23241745034135603722279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-22092170278 : Int) * 23241745034135603722279 ≤ (-466989685110861703628 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21139457200875525452234 rfl
  have hInt4 : (-466989685110861703628 : Int) * 1099511627776 < ((-22092170278 : Int)+1) * 23241745034135603722279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2102287833260078270044 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P05AtanRatio) = N3.frac (-22092170278) 1099511627776 := root129_rdn_cert (-22092170278 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-22092170278 : Int) * 549755813888 = (-11046085139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P05AtanRatio) = q11EdgeS004G039082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P05AtanUp_exact : rup q11EdgeS004G039082P05AtanRatio = q11EdgeS004G039082P05AtanUp := by
  have hBridge1 : q11EdgeS004G039082P05AtanRatio = N3.frac (-466989685110861703628) (23241745034135603722279) := rfl
  have hInt2 : 0 < (23241745034135603722279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-22092170277 : Int)-1) * 23241745034135603722279 < (-466989685110861703628 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21139457200875525452233 rfl
  have hInt4 : (-466989685110861703628 : Int) * 1099511627776 ≤ (-22092170277 : Int) * 23241745034135603722279 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2102287833260078270045 rfl
  have hBridge5 : (rup q11EdgeS004G039082P05AtanRatio) = N3.frac (-22092170277) 1099511627776 := root129_rup_cert (-22092170277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P05AtanUp = N3.frac (-22092170277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-22092170277 : Int) * 1099511627776 = (-22092170277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P05AtanRatio) = q11EdgeS004G039082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P05AtanH0 : Rat := ((8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G039082P05AtanH1 : Rat := ((9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G039082P05AtanH2 : Rat := ((19126125626528973241240444841410829468534683903319358867482996304447049117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G039082P05AtanH3 : Rat := ((9040202784358553185862220498679032927481353105199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G039082P05AtanH4 : Rat := ((3323447859968147900598095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G039082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P05AtanP1 : Rat := ((122015996898036649321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G039082P05AtanP2 : Rat := ((14887903499021689229278900955688729761041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G039082P05AtanP3 : Rat := ((1816562387154899410588767058860691371016391180283912644903161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G039082P05AtanP4 : Rat := ((221649670596182257305944395992812080263005764733014753856434862072053592961403681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G039082P05AtanP5 : Rat := ((27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G039082P05AtanP6 : Rat := ((3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G039082P05AtanH6_exact : hsum (-q11EdgeS004G039082P05AtanDown ^ 2) 6 0 = q11EdgeS004G039082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge8 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (-122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P05AtanH5_exact : hsum (-q11EdgeS004G039082P05AtanDown ^ 2) 5 1 = q11EdgeS004G039082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge8 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (-122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-122015996898036649321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH6)) = q11EdgeS004G039082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P05AtanDown ^ 2) 5 0 q11EdgeS004G039082P05AtanH6 q11EdgeS004G039082P05AtanH5 q11EdgeS004G039082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b50c036e32a60b0 : q11EdgeS004G039082P05AtanH4 = N3.frac (3323447859968147900598095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanH4_exact : hsum (-q11EdgeS004G039082P05AtanDown ^ 2) 4 2 = q11EdgeS004G039082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge8 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (-122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P05AtanH4 = N3.frac (3323447859968147900598095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b50c036e32a60b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122015996898036649321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-122015996898036649321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH5) = N3.frac (-122015996898036649321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-122015996898036649321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323447859968147900598095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH5)) = N3.frac (3323447859968147900598095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323447859968147900598095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323447859968147900598095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH5)) = q11EdgeS004G039082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P05AtanDown ^ 2) 4 1 q11EdgeS004G039082P05AtanH5 q11EdgeS004G039082P05AtanH4 q11EdgeS004G039082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_05b053a3d5ef8099 : q11EdgeS004G039082P05AtanH3 = N3.frac (9040202784358553185862220498679032927481353105199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanH3_exact : hsum (-q11EdgeS004G039082P05AtanDown ^ 2) 3 3 = q11EdgeS004G039082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge8 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (-122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P05AtanH3 = N3.frac (9040202784358553185862220498679032927481353105199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_05b053a3d5ef8099
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P05AtanH4 = N3.frac (3323447859968147900598095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b50c036e32a60b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-122015996898036649321 : Int) * (3323447859968147900598095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-405513803772660074725629107566893805675643495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH4) = N3.frac (-405513803772660074725629107566893805675643495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-405513803772660074725629107566893805675643495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040202784358553185862220498679032927481353105199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH4)) = N3.frac (9040202784358553185862220498679032927481353105199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040202784358553185862220498679032927481353105199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040202784358553185862220498679032927481353105199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH4)) = q11EdgeS004G039082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P05AtanDown ^ 2) 3 2 q11EdgeS004G039082P05AtanH4 q11EdgeS004G039082P05AtanH3 q11EdgeS004G039082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aa1778f421987b52 : q11EdgeS004G039082P05AtanH2 = N3.frac (19126125626528973241240444841410829468534683903319358867482996304447049117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanH2_exact : hsum (-q11EdgeS004G039082P05AtanDown ^ 2) 2 4 = q11EdgeS004G039082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge8 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (-122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P05AtanH2 = N3.frac (19126125626528973241240444841410829468534683903319358867482996304447049117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aa1778f421987b52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P05AtanH3 = N3.frac (9040202784358553185862220498679032927481353105199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_05b053a3d5ef8099
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-122015996898036649321 : Int) * (9040202784358553185862220498679032927481353105199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1103049354893915505739681764217017131958033507390532685504168784919879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH3) = N3.frac (-1103049354893915505739681764217017131958033507390532685504168784919879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1103049354893915505739681764217017131958033507390532685504168784919879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126125626528973241240444841410829468534683903319358867482996304447049117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH3)) = N3.frac (19126125626528973241240444841410829468534683903319358867482996304447049117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126125626528973241240444841410829468534683903319358867482996304447049117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126125626528973241240444841410829468534683903319358867482996304447049117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH3)) = q11EdgeS004G039082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P05AtanDown ^ 2) 2 3 q11EdgeS004G039082P05AtanH3 q11EdgeS004G039082P05AtanH2 q11EdgeS004G039082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3cfc0a454912c0a : q11EdgeS004G039082P05AtanH1 = N3.frac (9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanH1_exact : hsum (-q11EdgeS004G039082P05AtanDown ^ 2) 1 5 = q11EdgeS004G039082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge8 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (-122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P05AtanH1 = N3.frac (9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b3cfc0a454912c0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P05AtanH2 = N3.frac (19126125626528973241240444841410829468534683903319358867482996304447049117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aa1778f421987b52
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-122015996898036649321 : Int) * (19126125626528973241240444841410829468534683903319358867482996304447049117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2333693285118018465027892109897842501877510639334894010508160354299805189458729132696591699557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH2) = N3.frac (-2333693285118018465027892109897842501877510639334894010508160354299805189458729132696591699557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2333693285118018465027892109897842501877510639334894010508160354299805189458729132696591699557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH2)) = N3.frac (9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH2)) = q11EdgeS004G039082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P05AtanDown ^ 2) 1 4 q11EdgeS004G039082P05AtanH2 q11EdgeS004G039082P05AtanH1 q11EdgeS004G039082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_099c9911d6229538 : q11EdgeS004G039082P05AtanH0 = N3.frac (8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanH0_exact : hsum (-q11EdgeS004G039082P05AtanDown ^ 2) 0 6 = q11EdgeS004G039082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge8 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (-122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P05AtanH0 = N3.frac (8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_099c9911d6229538
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P05AtanH1 = N3.frac (9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b3cfc0a454912c0a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-122015996898036649321 : Int) * (9634639066436175517340636446272261112053293283586969595398995968687355598234915627416214386471323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1175580090443979110818683601560249313563204395051723374580081530067789903732388528314069396790825013575610659573921683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH1) = N3.frac (-1175580090443979110818683601560249313563204395051723374580081530067789903732388528314069396790825013575610659573921683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1175580090443979110818683601560249313563204395051723374580081530067789903732388528314069396790825013575610659573921683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH1)) = N3.frac (8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P05AtanDown ^ 2)) * q11EdgeS004G039082P05AtanH1)) = q11EdgeS004G039082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P05AtanDown ^ 2) 0 5 q11EdgeS004G039082P05AtanH1 q11EdgeS004G039082P05AtanH0 q11EdgeS004G039082P05AtanH1_exact hBridge33
theorem q11EdgeS004G039082P05AtanP0_exact : (q11EdgeS004G039082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7855b9538f96a194 : q11EdgeS004G039082P05AtanP1 = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanP1_exact : (q11EdgeS004G039082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P05AtanP1 = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7855b9538f96a194
  have hBridge2 : q11EdgeS004G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge10 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (122015996898036649321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P05AtanP0 * (q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122015996898036649321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (122015996898036649321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P05AtanP0 * (q11EdgeS004G039082P05AtanDown ^ 2)) = q11EdgeS004G039082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05AtanDown ^ 2) 0 q11EdgeS004G039082P05AtanP0 q11EdgeS004G039082P05AtanP1 q11EdgeS004G039082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_414173712aec6668 : q11EdgeS004G039082P05AtanP2 = N3.frac (14887903499021689229278900955688729761041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanP2_exact : (q11EdgeS004G039082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P05AtanP2 = N3.frac (14887903499021689229278900955688729761041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_414173712aec6668
  have hBridge2 : q11EdgeS004G039082P05AtanP1 = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7855b9538f96a194
  have hBridge3 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge10 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122015996898036649321 : Int) * (122015996898036649321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14887903499021689229278900955688729761041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P05AtanP1 * (q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (14887903499021689229278900955688729761041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14887903499021689229278900955688729761041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14887903499021689229278900955688729761041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P05AtanP1 * (q11EdgeS004G039082P05AtanDown ^ 2)) = q11EdgeS004G039082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05AtanDown ^ 2) 1 q11EdgeS004G039082P05AtanP1 q11EdgeS004G039082P05AtanP2 q11EdgeS004G039082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b94e20cf5cf1861b : q11EdgeS004G039082P05AtanP3 = N3.frac (1816562387154899410588767058860691371016391180283912644903161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanP3_exact : (q11EdgeS004G039082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P05AtanP3 = N3.frac (1816562387154899410588767058860691371016391180283912644903161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b94e20cf5cf1861b
  have hBridge2 : q11EdgeS004G039082P05AtanP2 = N3.frac (14887903499021689229278900955688729761041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_414173712aec6668
  have hBridge3 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge10 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14887903499021689229278900955688729761041 : Int) * (122015996898036649321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1816562387154899410588767058860691371016391180283912644903161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P05AtanP2 * (q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (1816562387154899410588767058860691371016391180283912644903161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1816562387154899410588767058860691371016391180283912644903161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1816562387154899410588767058860691371016391180283912644903161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P05AtanP2 * (q11EdgeS004G039082P05AtanDown ^ 2)) = q11EdgeS004G039082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05AtanDown ^ 2) 2 q11EdgeS004G039082P05AtanP2 q11EdgeS004G039082P05AtanP3 q11EdgeS004G039082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_882e67e50f22122d : q11EdgeS004G039082P05AtanP4 = N3.frac (221649670596182257305944395992812080263005764733014753856434862072053592961403681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanP4_exact : (q11EdgeS004G039082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P05AtanP4 = N3.frac (221649670596182257305944395992812080263005764733014753856434862072053592961403681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_882e67e50f22122d
  have hBridge2 : q11EdgeS004G039082P05AtanP3 = N3.frac (1816562387154899410588767058860691371016391180283912644903161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b94e20cf5cf1861b
  have hBridge3 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge10 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1816562387154899410588767058860691371016391180283912644903161 : Int) * (122015996898036649321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (221649670596182257305944395992812080263005764733014753856434862072053592961403681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P05AtanP3 * (q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (221649670596182257305944395992812080263005764733014753856434862072053592961403681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221649670596182257305944395992812080263005764733014753856434862072053592961403681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (221649670596182257305944395992812080263005764733014753856434862072053592961403681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P05AtanP3 * (q11EdgeS004G039082P05AtanDown ^ 2)) = q11EdgeS004G039082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05AtanDown ^ 2) 3 q11EdgeS004G039082P05AtanP3 q11EdgeS004G039082P05AtanP4 q11EdgeS004G039082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b690aa5b0b979d7d : q11EdgeS004G039082P05AtanP5 = N3.frac (27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanP5_exact : (q11EdgeS004G039082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P05AtanP5 = N3.frac (27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b690aa5b0b979d7d
  have hBridge2 : q11EdgeS004G039082P05AtanP4 = N3.frac (221649670596182257305944395992812080263005764733014753856434862072053592961403681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_882e67e50f22122d
  have hBridge3 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge10 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221649670596182257305944395992812080263005764733014753856434862072053592961403681 : Int) * (122015996898036649321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P05AtanP4 * (q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P05AtanP4 * (q11EdgeS004G039082P05AtanDown ^ 2)) = q11EdgeS004G039082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05AtanDown ^ 2) 4 q11EdgeS004G039082P05AtanP4 q11EdgeS004G039082P05AtanP5 q11EdgeS004G039082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1129125849843730 : q11EdgeS004G039082P05AtanP6 = N3.frac (3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanP6_exact : (q11EdgeS004G039082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P05AtanP6 = N3.frac (3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1129125849843730
  have hBridge2 : q11EdgeS004G039082P05AtanP5 = N3.frac (27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b690aa5b0b979d7d
  have hBridge3 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11046085139 : Int) * (-11046085139 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (122015996898036649321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P05AtanDown ^ 2) = (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanDown) := pow_two q11EdgeS004G039082P05AtanDown
  have hBridge10 : (q11EdgeS004G039082P05AtanDown ^ 2) = N3.frac (122015996898036649321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27044805519914619428011973003341952567044730097441882667431540404934569520444055591879427362115550601 : Int) * (122015996898036649321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P05AtanP5 * (q11EdgeS004G039082P05AtanDown ^ 2)) = N3.frac (3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P05AtanP5 * (q11EdgeS004G039082P05AtanDown ^ 2)) = q11EdgeS004G039082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P05AtanDown ^ 2) 5 q11EdgeS004G039082P05AtanP5 q11EdgeS004G039082P05AtanP6 q11EdgeS004G039082P05AtanP5_exact hBridge19
def q11EdgeS004G039082P05AtanSeries : QI := ⟨((-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651 : Rat) / (45045 * 2 ^ 507)), ((-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G039082P05AtanShifted : QI := ⟨((1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G039082P05AtanPositive : QI := ⟨((1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G039082P05AtanValue : QI := ⟨((342723876801 : Rat) / 549755813888), ((171361938401 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_dee478485b009f0f : q11EdgeS004G039082P05AtanSeries.lo = N3.frac (-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0de430b163d8d7a : q11EdgeS004G039082P05AtanSeries.hi = N3.frac (-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanSeries_exact : atser q11EdgeS004G039082P05AtanRatio = q11EdgeS004G039082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P05AtanRatio q11EdgeS004G039082P05AtanDown q11EdgeS004G039082P05AtanUp q11EdgeS004G039082P05AtanH0 q11EdgeS004G039082P05AtanP6 q11EdgeS004G039082P05AtanSeries
    q11EdgeS004G039082P05AtanDown_exact q11EdgeS004G039082P05AtanUp_exact q11EdgeS004G039082P05AtanH0_exact q11EdgeS004G039082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P05AtanDown = N3.frac (-11046085139) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G039082P05AtanUp = N3.frac (-22092170277) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P05AtanH0 = N3.frac (8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_099c9911d6229538
  have hBridge7 : q11EdgeS004G039082P05AtanP6 = N3.frac (3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1129125849843730
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11046085139 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11046085138 rfl
  have hBridge11 : q11EdgeS004G039082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11046085139 : Int) * (8736613314021995731004181249006287548100919776223365729709633463795463470143489036658913615286488067491702212470865594477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-96505374493207907363366728041510811402638317612372125731507472989568163573169364445447451897700839069820920814987848913618790177303 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanH0) = N3.frac (-96505374493207907363366728041510811402638317612372125731507472989568163573169364445447451897700839069820920814987848913618790177303) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G039082P05AtanDown) = N3.frac (11046085139) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11046085139) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11046085139 : Int) * (3299898906425906655112041355062641475244235737889112389619306308512581133269292151703651333261835978975868391751067791921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36450964270473559107634318392110866413780388779709623596874597281949771650737706521983036524381102803220856281741300123720102362019 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G039082P05AtanDown) * q11EdgeS004G039082P05AtanP6) = N3.frac (36450964270473559107634318392110866413780388779709623596874597281949771650737706521983036524381102803220856281741300123720102362019) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (36450964270473559107634318392110866413780388779709623596874597281949771650737706521983036524381102803220856281741300123720102362019 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36450964270473559107634318392110866413780388779709623596874597281949771650737706521983036524381102803220856281741300123720102362019 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G039082P05AtanDown) * q11EdgeS004G039082P05AtanP6) / (13 : Rat)) = N3.frac (36450964270473559107634318392110866413780388779709623596874597281949771650737706521983036524381102803220856281741300123720102362019) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-96505374493207907363366728041510811402638317612372125731507472989568163573169364445447451897700839069820920814987848913618790177303 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36450964270473559107634318392110866413780388779709623596874597281949771650737706521983036524381102803220856281741300123720102362019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanH0) - (((-q11EdgeS004G039082P05AtanDown) * q11EdgeS004G039082P05AtanP6) / (13 : Rat))) = N3.frac (-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-96505374493207907363366728041510811402638317612372125731507472989568163573169364445447451897700839069820920814987848913618790177303 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36450964270473559107634318392110866413780388779709623596874597281949771650737706521983036524381102803220856281741300123720102362019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-379170476608358818584390195533510551645406707812033155219972807381563052633981475397219282423260789600160228912802033841424674951452930019012397277715254981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanH0) + (((-q11EdgeS004G039082P05AtanDown) * q11EdgeS004G039082P05AtanP6) / (13 : Rat))) = N3.frac (-379170476608358818584390195533510551645406707812033155219972807381563052633981475397219282423260789600160228912802033841424674951452930019012397277715254981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22092170277 : Int) * 549755813888 - (-11046085139 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G039082P05AtanUp - q11EdgeS004G039082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-379170476608358818584390195533510551645406707812033155219972807381563052633981475397219282423260789600160228912802033841424674951452930019012397277715254981 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanH0) + (((-q11EdgeS004G039082P05AtanDown) * q11EdgeS004G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P05AtanUp - q11EdgeS004G039082P05AtanDown)) = N3.frac (-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G039082P05AtanSeries.lo = N3.frac (-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dee478485b009f0f
  have hBridge53 : q11EdgeS004G039082P05AtanSeries.hi = N3.frac (-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0de430b163d8d7a
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanH0) - (((-q11EdgeS004G039082P05AtanDown) * q11EdgeS004G039082P05AtanP6) / (13 : Rat))) = q11EdgeS004G039082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G039082P05AtanDown * q11EdgeS004G039082P05AtanH0) + (((-q11EdgeS004G039082P05AtanDown) * q11EdgeS004G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P05AtanUp - q11EdgeS004G039082P05AtanDown)) = q11EdgeS004G039082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5a5cc2efc5514232 : q11EdgeS004G039082P05AtanShifted.lo = N3.frac (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf4c513cd6f2de64 : q11EdgeS004G039082P05AtanShifted.hi = N3.frac (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanShifted_exact : atanS q11EdgeS004G039082P05AtanReduced = q11EdgeS004G039082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P05AtanReduced q11EdgeS004G039082P05AtanRatio q11EdgeS004G039082P05AtanIndex q11EdgeS004G039082P05AtanSeries q11EdgeS004G039082P05AtanShifted
    q11EdgeS004G039082P05AtanIndex_exact q11EdgeS004G039082P05AtanRatio_exact q11EdgeS004G039082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P05AtanSeries.lo = N3.frac (-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dee478485b009f0f
  have hBridge9 : q11EdgeS004G039082P05AtanSeries.hi = N3.frac (-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0de430b163d8d7a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-379170476608358818584642800715904933410022613638490483524220305475806440325507816356383194340800401906357571355915994883850995485485397228869777587084046651 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G039082P05AtanSeries.lo) = N3.frac (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-379170476591193393358684156707511522444230782977750244656454298410560766837310959042832521881473779295900585865817853651927145492428826739657717002859073221 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G039082P05AtanSeries.hi) = N3.frac (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P05AtanShifted.lo = N3.frac (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a5cc2efc5514232
  have hBridge21 : q11EdgeS004G039082P05AtanShifted.hi = N3.frac (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf4c513cd6f2de64
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G039082P05AtanSeries.lo) = q11EdgeS004G039082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G039082P05AtanSeries.hi) = q11EdgeS004G039082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8df4a67d24a8349c : q11EdgeS004G039082P05AtanPositive.lo = N3.frac (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d826a1c1ccfe820 : q11EdgeS004G039082P05AtanPositive.hi = N3.frac (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P05AtanPositive_exact : atanP q11EdgeS004G039082P05AtanMagnitude = q11EdgeS004G039082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P05AtanMagnitude q11EdgeS004G039082P05AtanReduced q11EdgeS004G039082P05AtanShifted q11EdgeS004G039082P05AtanPositive
    q11EdgeS004G039082P05AtanReduced_exact q11EdgeS004G039082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P05AtanMagnitude = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hInt5 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (2714291054478534574093 : Int) * 1 ≤ (1 : Int) * 3774717967675000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1060426913196465425907 rfl
  have hBridge8 : q11EdgeS004G039082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P05AtanShifted.lo = N3.frac (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a5cc2efc5514232
  have hBridge10 : q11EdgeS004G039082P05AtanShifted.hi = N3.frac (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf4c513cd6f2de64
  have hBridge11 : q11EdgeS004G039082P05AtanPositive.lo = N3.frac (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8df4a67d24a8349c
  have hBridge12 : q11EdgeS004G039082P05AtanPositive.hi = N3.frac (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d826a1c1ccfe820
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G039082P05AtanShifted.lo = q11EdgeS004G039082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G039082P05AtanShifted.hi = q11EdgeS004G039082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G039082P05AtanValue_exact : atanI q11EdgeS004G039082P05AtanArgument = q11EdgeS004G039082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P05AtanArgument q11EdgeS004G039082P05AtanMagnitude q11EdgeS004G039082P05AtanPositive q11EdgeS004G039082P05AtanValue
    q11EdgeS004G039082P05AtanMagnitude_exact q11EdgeS004G039082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P05AtanArgument = N3.frac (2714291054478534574093) (3774717967675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt7 : (0 : Int) * 3774717967675000000000 ≤ (2714291054478534574093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2714291054478534574093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P05AtanPositive.lo = N3.frac (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8df4a67d24a8349c
  have hBridge10 : q11EdgeS004G039082P05AtanPositive.hi = N3.frac (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d826a1c1ccfe820
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (685447753602 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 770887989882354978004041268266463910160317638438421776026019330816359069559947129392235576585292249074397902375749319822668749100553951399642834716975489764621507574628352 rfl
  have hInt13 : (1122093406733575811238727221477404334314314318152139537877925169000135769496927637554356566668956678496069836689520957098517886787433817751199700055737420671271436267274677 : Int) * 1099511627776 < ((685447753602 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1029037302264638558797034536098760745742986084266776630251749952336599266121798052794250035094643697689050470262506825179897062924707370989116729800400510235378492425371647 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P05AtanPositive.lo) = N3.frac (685447753602) 1099511627776 := root129_rdn_cert (685447753602 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((685447753604 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 770887991887881339021211607100554934514226274654055196000668009882862601041254812932180695897919177724473794523366266870458816406701016603774155944606831232610485170864127 rfl
  have hInt17 : (1122093406735212833757346017696255106210127218627366983190010381050443895443812559520152525841900255210778236353219835042039209648240463263230698769548053147491677765385803 : Int) * 1099511627776 ≤ (685447753604 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1029037300259112197779864197264669721389077448051143210277101273270095734640490369254304915782016769038974578114889878132106995618560305784985408572769168767389514829135872 rfl
  have hBridge18 : (rup q11EdgeS004G039082P05AtanPositive.hi) = N3.frac (685447753604) 1099511627776 := root129_rup_cert (685447753604 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P05AtanValue.lo = N3.frac (342723876801) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G039082P05AtanValue.hi = N3.frac (171361938401) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (685447753602 : Int) * 549755813888 = (342723876801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P05AtanPositive.lo) = q11EdgeS004G039082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (685447753604 : Int) * 274877906944 = (171361938401 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P05AtanPositive.hi) = q11EdgeS004G039082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P05 : EV := ⟨⟨((52591335831 : Rat) / 549755813888), ((105182671667 : Rat) / 1099511627776)⟩, ⟨((570531332077 : Rat) / 2199023255552), ((35658208255 : Rat) / 137438953472)⟩, ⟨((342723876801 : Rat) / 549755813888), ((171361938401 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G039082P05AtU_exact : edge q11EdgeS004G039082P05U q11EdgeS004G039082Y = q11EdgeS004G039082P05 := by
  refine q11Edge082_exact q11EdgeS004G039082P05U q11EdgeS004G039082Y q11EdgeS004G039082P05LogArgument q11EdgeS004G039082P05AtanArgument q11EdgeS004G039082P05LogValue q11EdgeS004G039082P05AtanValue q11EdgeS004G039082P05
    q11EdgeS004G039082P05LogArgument_exact q11EdgeS004G039082P05AtanArgument_exact q11EdgeS004G039082P05LogValue_exact q11EdgeS004G039082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P05U = N3.frac (2714291054478534574093) (3586821054937051722500) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (3586821054937051722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3586821054937051722499 rfl
  have hInt18 : (0 : Int) * 3586821054937051722500 ≤ (2714291054478534574093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2714291054478534574093 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P05LogValue.lo = N3.frac (570531332077) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082P05LogValue.hi = N3.frac (35658208255) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (570531332077 : Int) * (2199023255552 : Int) = (570531332077 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.lo) = N3.frac (570531332077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (35658208255 : Int) * (137438953472 : Int) = (35658208255 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.hi) = N3.frac (35658208255) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P05AtanValue.lo = N3.frac (342723876801) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G039082P05AtanValue.hi = N3.frac (171361938401) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((570531332077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1628491923475 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1628491923475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (315500116532405380849622371532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2714291054478534574093 : Int) * (-1628491923475 : Int) * (315500116532405380849622371532800 : Int) = (-176808042407149391266559978941327 : Int) * 3586821054937051722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.lo) - (1 : Rat))) = N3.frac (-176808042407149391266559978941327) (315500116532405380849622371532800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (342723876801 : Int) * (6162111651023542594719186944 : Int) = (4042768674099899376273984375 : Int) * 1434728421974820689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P05AtanValue.lo) = N3.frac (4042768674099899376273984375) (6162111651023542594719186944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (315500116532405380849622371532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (315500116532405380849622371532800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-176808042407149391266559978941327 : Int) * 6162111651023542594719186944 + (4042768674099899376273984375 : Int) * 315500116532405380849622371532800) * (315500116532405380849622371532800 : Int) = (30181713706765456798668021058673 : Int) * 315500116532405380849622371532800 * 6162111651023542594719186944 := rfl
  have hBridge57 : ((q11EdgeS004G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P05AtanValue.lo)) = N3.frac (30181713706765456798668021058673) (315500116532405380849622371532800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((35658208255 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-101780745217 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.hi) - (1 : Rat)) = N3.frac (-101780745217) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (492968932081883407577534955520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2714291054478534574093 : Int) * (-101780745217 : Int) * (492968932081883407577534955520000 : Int) = (-276262566260661994281285241863181 : Int) * 3586821054937051722500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.hi) - (1 : Rat))) = N3.frac (-276262566260661994281285241863181) (492968932081883407577534955520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (171361938401 : Int) * (3081055825511771297359593472 : Int) = (2021384337055847684961484375 : Int) * 1434728421974820689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P05AtanValue.hi) = N3.frac (2021384337055847684961484375) (3081055825511771297359593472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (492968932081883407577534955520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (492968932081883407577534955520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-276262566260661994281285241863181 : Int) * 3081055825511771297359593472 + (2021384337055847684961484375 : Int) * 492968932081883407577534955520000) * (492968932081883407577534955520000 : Int) = (47158927668273635312552258136819 : Int) * 492968932081883407577534955520000 * 3081055825511771297359593472 := rfl
  have hBridge77 : ((q11EdgeS004G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P05AtanValue.hi)) = N3.frac (47158927668273635312552258136819) (492968932081883407577534955520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (315500116532405380849622371532800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (105182671662 : Int) * 315500116532405380849622371532800 ≤ (30181713706765456798668021058673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244164991563789241233918968987648 rfl
  have hInt80 : (30181713706765456798668021058673 : Int) * 1099511627776 < ((105182671662 : Int)+1) * 315500116532405380849622371532800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71335124968616139615703402545151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P05AtanValue.lo))) = N3.frac (105182671662) 1099511627776 := root129_rdn_cert (105182671662 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (492968932081883407577534955520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((105182671667 : Int)-1) * 492968932081883407577534955520000 < (47158927668273635312552258136819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6792628168212204980325312364543 rfl
  have hInt84 : (47158927668273635312552258136819 : Int) * 1099511627776 ≤ (105182671667 : Int) * 492968932081883407577534955520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486176303913671202597209643155456 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P05AtanValue.hi))) = N3.frac (105182671667) 1099511627776 := root129_rup_cert (105182671667 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P05.g.lo = N3.frac (52591335831) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105182671662 : Int) * 549755813888 = (52591335831 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P05AtanValue.lo))) = q11EdgeS004G039082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P05.g.hi = N3.frac (105182671667) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105182671667 : Int) * 1099511627776 = (105182671667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P05AtanValue.hi))) = q11EdgeS004G039082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P05.l.lo = N3.frac (570531332077) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (570531332077 : Int) * 2199023255552 = (570531332077 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.lo) = q11EdgeS004G039082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P05.l.hi = N3.frac (35658208255) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (35658208255 : Int) * 137438953472 = (35658208255 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P05LogValue.hi) = q11EdgeS004G039082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P05.a.lo = N3.frac (342723876801) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (342723876801 : Int) * 549755813888 = (342723876801 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G039082P05AtanValue.lo = q11EdgeS004G039082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P05.a.hi = N3.frac (171361938401) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (171361938401 : Int) * 274877906944 = (171361938401 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G039082P05AtanValue.hi = q11EdgeS004G039082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P05_exact : edge (q11EdgeS004G039082X - pinnedEdge 5) q11EdgeS004G039082Y = q11EdgeS004G039082P05 := by
  rw [q11EdgeS004G039082P05U_exact]
  exact q11EdgeS004G039082P05AtU_exact

end Li2Lean.P0.Q11Data
end
