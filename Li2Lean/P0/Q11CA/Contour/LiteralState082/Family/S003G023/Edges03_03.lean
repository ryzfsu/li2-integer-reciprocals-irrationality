/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G023.Coordinates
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
def q11EdgeS003G023082P03U : Rat := ((2205876747174426760311 : Rat) / 1276926280734743601250)
def q11EdgeS003G023082P03LogArgument : Rat := ((5042397359726166027423485721346591044816721 : Rat) / 1630540726431065227535779859577819001562500)
def q11EdgeS003G023082P03AtanArgument : Rat := ((2205876747174426760311 : Rat) / 420125143262500000000)
theorem q11EdgeS003G023082P03U_exact : q11EdgeS003G023082X - pinnedEdge 3 = q11EdgeS003G023082P03U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1276926280734743601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (20 : Int) * 5107705122938974405000) * (1276926280734743601250 : Int) = (2205876747174426760311 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 3) = N3.frac (2205876747174426760311) (1276926280734743601250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P03U = N3.frac (2205876747174426760311) (1276926280734743601250) := rfl
  have hInt9 : (1276926280734743601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1276926280734743601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2205876747174426760311 : Int) * 1276926280734743601250 = (2205876747174426760311 : Int) * 1276926280734743601250 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 3) = q11EdgeS003G023082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P03LogArgument_exact : q11EdgeS003G023082P03U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P03LogArgument := by
  have hBridge1 : q11EdgeS003G023082P03U = N3.frac (2205876747174426760311) (1276926280734743601250) := rfl
  have hInt2 : (1276926280734743601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1276926280734743601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1630540726431065227535779859577819001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2205876747174426760311 : Int) * (2205876747174426760311 : Int) * (1630540726431065227535779859577819001562500 : Int) = (4865892223724829878279579471346591044816721 : Int) * 1276926280734743601250 * 1276926280734743601250 := rfl
  have hBridge6 : (q11EdgeS003G023082P03U * q11EdgeS003G023082P03U) = N3.frac (4865892223724829878279579471346591044816721) (1630540726431065227535779859577819001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03U ^ 2) = (q11EdgeS003G023082P03U * q11EdgeS003G023082P03U) := pow_two q11EdgeS003G023082P03U
  have hBridge8 : (q11EdgeS003G023082P03U ^ 2) = N3.frac (4865892223724829878279579471346591044816721) (1630540726431065227535779859577819001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (1630540726431065227535779859577819001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1630540726431065227535779859577819001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4865892223724829878279579471346591044816721 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 1630540726431065227535779859577819001562500) * (1630540726431065227535779859577819001562500 : Int) = (5042397359726166027423485721346591044816721 : Int) * 1630540726431065227535779859577819001562500 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P03U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (5042397359726166027423485721346591044816721) (1630540726431065227535779859577819001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P03LogArgument = N3.frac (5042397359726166027423485721346591044816721) (1630540726431065227535779859577819001562500) := rfl
  have hInt23 : (1630540726431065227535779859577819001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1630540726431065227535779859577819001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5042397359726166027423485721346591044816721 : Int) * 1630540726431065227535779859577819001562500 = (5042397359726166027423485721346591044816721 : Int) * 1630540726431065227535779859577819001562500 := rfl
  have hBridge26 : ((q11EdgeS003G023082P03U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P03AtanArgument_exact : q11EdgeS003G023082P03U / q11EdgeS003G023082Y = q11EdgeS003G023082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P03U = N3.frac (2205876747174426760311) (1276926280734743601250) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (1276926280734743601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (420125143262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2205876747174426760311 : Int) * 1021541024587794881 * (420125143262500000000 : Int) = (2205876747174426760311 : Int) * 1276926280734743601250 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P03U / q11EdgeS003G023082Y) = N3.frac (2205876747174426760311) (420125143262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P03AtanArgument = N3.frac (2205876747174426760311) (420125143262500000000) := rfl
  have hInt10 : (420125143262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (420125143262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2205876747174426760311 : Int) * 420125143262500000000 = (2205876747174426760311 : Int) * 420125143262500000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P03U / q11EdgeS003G023082Y) = q11EdgeS003G023082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P03LogK : Int := 2
def q11EdgeS003G023082P03LogDown : Rat := ((850051525701 : Rat) / 1099511627776)
def q11EdgeS003G023082P03LogUp : Rat := ((425025762851 : Rat) / 549755813888)
def q11EdgeS003G023082P03LogY : Rat := ((-249460102075 : Rat) / 1949563153477)
theorem q11EdgeS003G023082P03LogK_exact : logRed q11EdgeS003G023082P03LogArgument = q11EdgeS003G023082P03LogK := by
  have hBridge1 : q11EdgeS003G023082P03LogArgument = N3.frac (5042397359726166027423485721346591044816721) (1630540726431065227535779859577819001562500) := rfl
  have hInt2 : (1630540726431065227535779859577819001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (289753219244104084229101879612920077591181 : Int) * 5042397359726166027423485721346591044816721 + (-896052974332374986336217824766616848110279 : Int) * 1630540726431065227535779859577819001562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P03LogArgument.num = (5042397359726166027423485721346591044816721 : Int) ∧ q11EdgeS003G023082P03LogArgument.den = (1630540726431065227535779859577819001562500 : Nat) := N3.canonical hInt2 (289753219244104084229101879612920077591181) (-896052974332374986336217824766616848110279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5042397359726166027423485721346591044816721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5042397359726166027423485721346591044816721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5042397359726166027423485721346591044816721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1630540726431065227535779859577819001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1630540726431065227535779859577819001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1630540726431065227535779859577819001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1630540726431065227535779859577819001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3261081452862130455071559719155638003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5042397359726166027423485721346591044816721 : Int) * 1 * (3261081452862130455071559719155638003125000 : Int) = (5042397359726166027423485721346591044816721 : Int) * 1630540726431065227535779859577819001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P03LogArgument / pow2z (1 : Int)) = N3.frac (5042397359726166027423485721346591044816721) (3261081452862130455071559719155638003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3261081452862130455071559719155638003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3261081452862130455071559719155638003124999 rfl
  have hInt41 : (4 : Int) * 3261081452862130455071559719155638003125000 < (5042397359726166027423485721346591044816721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2082866267729976261984218287417221121950162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G023082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5042397359726166027423485721346591044816721 : Int) - (Nat.log2 1630540726431065227535779859577819001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G023082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G023082P03LogDown_exact : rdn (q11EdgeS003G023082P03LogArgument / pow2z q11EdgeS003G023082P03LogK) = q11EdgeS003G023082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogArgument = N3.frac (5042397359726166027423485721346591044816721) (1630540726431065227535779859577819001562500) := rfl
  have hInt10 : (1630540726431065227535779859577819001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5042397359726166027423485721346591044816721 : Int) * 1 * (6522162905724260910143119438311276006250000 : Int) = (5042397359726166027423485721346591044816721 : Int) * 1630540726431065227535779859577819001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P03LogArgument / pow2z q11EdgeS003G023082P03LogK) = N3.frac (5042397359726166027423485721346591044816721) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6522162905724260910143119438311276006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (850051525701 : Int) * 6522162905724260910143119438311276006250000 ≤ (5042397359726166027423485721346591044816721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4546021354274695965713550290090962661592496 rfl
  have hInt18 : (5042397359726166027423485721346591044816721 : Int) * 1099511627776 < ((850051525701 : Int)+1) * 6522162905724260910143119438311276006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1976141551449564944429569148220313344657503 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P03LogArgument / pow2z q11EdgeS003G023082P03LogK)) = N3.frac (850051525701) 1099511627776 := root129_rdn_cert (850051525701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P03LogDown = N3.frac (850051525701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (850051525701 : Int) * 1099511627776 = (850051525701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P03LogArgument / pow2z q11EdgeS003G023082P03LogK)) = q11EdgeS003G023082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P03LogUp_exact : rup (q11EdgeS003G023082P03LogArgument / pow2z q11EdgeS003G023082P03LogK) = q11EdgeS003G023082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogArgument = N3.frac (5042397359726166027423485721346591044816721) (1630540726431065227535779859577819001562500) := rfl
  have hInt10 : (1630540726431065227535779859577819001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5042397359726166027423485721346591044816721 : Int) * 1 * (6522162905724260910143119438311276006250000 : Int) = (5042397359726166027423485721346591044816721 : Int) * 1630540726431065227535779859577819001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P03LogArgument / pow2z q11EdgeS003G023082P03LogK) = N3.frac (5042397359726166027423485721346591044816721) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6522162905724260910143119438311276006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((850051525702 : Int)-1) * 6522162905724260910143119438311276006250000 < (5042397359726166027423485721346591044816721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4546021354274695965713550290090962661592495 rfl
  have hInt18 : (5042397359726166027423485721346591044816721 : Int) * 1099511627776 ≤ (850051525702 : Int) * 6522162905724260910143119438311276006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1976141551449564944429569148220313344657504 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P03LogArgument / pow2z q11EdgeS003G023082P03LogK)) = N3.frac (850051525702) 1099511627776 := root129_rup_cert (850051525702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P03LogUp = N3.frac (425025762851) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (850051525702 : Int) * 549755813888 = (425025762851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P03LogArgument / pow2z q11EdgeS003G023082P03LogK)) = q11EdgeS003G023082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P03LogY_exact : logCoordinate q11EdgeS003G023082P03LogDown = q11EdgeS003G023082P03LogY := by
  have hBridge1 : q11EdgeS003G023082P03LogDown = N3.frac (850051525701) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((850051525701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-249460102075 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P03LogDown - (1 : Rat)) = N3.frac (-249460102075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((850051525701 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1949563153477 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P03LogDown + (1 : Rat)) = N3.frac (1949563153477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-249460102075 : Int) * 1099511627776 * (1949563153477 : Int) = (-249460102075 : Int) * 1099511627776 * (1949563153477 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P03LogDown - (1 : Rat)) / (q11EdgeS003G023082P03LogDown + (1 : Rat))) = N3.frac (-249460102075) (1949563153477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P03LogDown = ((q11EdgeS003G023082P03LogDown - (1 : Rat)) / (q11EdgeS003G023082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P03LogDown = N3.frac (-249460102075) (1949563153477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt23 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-249460102075 : Int) * 1949563153477 = (-249460102075 : Int) * 1949563153477 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P03LogDown = q11EdgeS003G023082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P03LogH0 : Rat := ((552705179160205258262310727474546003196415425530580959070944899596572112657311866258065742826503042261089976220234455200543132 : Rat) / 549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757)
def q11EdgeS003G023082P03LogH1 : Rat := ((48686223166960738123600321490498966879371105927348754942083870235663840131229704877760390095114919911 : Rat) / 144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733)
def q11EdgeS003G023082P03LogH2 : Rat := ((38500951494826862275951339615114565508916690186861470771636230004643232313952 : Rat) / 190251061145878728434148051691588769132107559688540532124211243361177634210385)
def q11EdgeS003G023082P03LogH3 : Rat := ((1448615730995220025393765600828807620354629026949759 : Rat) / 10011115389982540705129172219940119715441075878595813)
def q11EdgeS003G023082P03LogH4 : Rat := ((42368834466092456002835444 : Rat) / 376278852450123281061763371)
def q11EdgeS003G023082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P03LogP1 : Rat := ((62230342527269419305625 : Rat) / 3800796489395184657189529)
def q11EdgeS003G023082P03LogP2 : Rat := ((3872615531061276857073933082390993457156640625 : Rat) / 14446053953798760036261431774805367554749027241841)
def q11EdgeS003G023082P03LogP3 : Rat := ((240994190974366624029019998510427176399019142958374419679045166015625 : Rat) / 54906511153211754237849365567558086329612571338684136255183620017655882889)
def q11EdgeS003G023082P03LogP4 : Rat := ((14997151051417015377794515793456986976248329517317173365168757929884614267975317535400390625 : Rat) / 208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281)
def q11EdgeS003G023082P03LogP5 : Rat := ((933277846862879577698805038604334830462317836623657769920014841396798506805788602222004634408376068973541259765625 : Rat) / 793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649)
def q11EdgeS003G023082P03LogP6 : Rat := ((58078200083389491591206740091352819815559543948570007983018679043865836610085185341429554097755844590751086558568646082937717437744140625 : Rat) / 3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321)
theorem q11EdgeS003G023082P03LogH6_exact : hsum (q11EdgeS003G023082P03LogY ^ 2) 6 0 = q11EdgeS003G023082P03LogH6 := by
  have hBridge1 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt2 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge6 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge8 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P03LogH5_exact : hsum (q11EdgeS003G023082P03LogY ^ 2) 5 1 = q11EdgeS003G023082P03LogH5 := by
  have hBridge1 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt2 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge6 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge8 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62230342527269419305625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3800796489395184657189529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH6)) = q11EdgeS003G023082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 5 0 q11EdgeS003G023082P03LogH6 q11EdgeS003G023082P03LogH5 q11EdgeS003G023082P03LogH6_exact hBridge32
theorem q11EdgeS003G023082P03LogH4_exact : hsum (q11EdgeS003G023082P03LogY ^ 2) 4 2 = q11EdgeS003G023082P03LogH4 := by
  have hBridge1 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt2 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge6 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge8 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogH4 = N3.frac (42368834466092456002835444) (376278852450123281061763371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41808761383347031229084819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62230342527269419305625 : Int) * (1 : Int) * (41808761383347031229084819 : Int) = (62230342527269419305625 : Int) * 3800796489395184657189529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH5) = N3.frac (62230342527269419305625) (41808761383347031229084819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41808761383347031229084819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376278852450123281061763371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41808761383347031229084819 + (62230342527269419305625 : Int) * 9) * (376278852450123281061763371 : Int) = (42368834466092456002835444 : Int) * 9 * 41808761383347031229084819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH5)) = N3.frac (42368834466092456002835444) (376278852450123281061763371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376278852450123281061763371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376278852450123281061763371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42368834466092456002835444 : Int) * 376278852450123281061763371 = (42368834466092456002835444 : Int) * 376278852450123281061763371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH5)) = q11EdgeS003G023082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 4 1 q11EdgeS003G023082P03LogH5 q11EdgeS003G023082P03LogH4 q11EdgeS003G023082P03LogH5_exact hBridge32
theorem q11EdgeS003G023082P03LogH3_exact : hsum (q11EdgeS003G023082P03LogY ^ 2) 3 3 = q11EdgeS003G023082P03LogH3 := by
  have hBridge1 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt2 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge6 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge8 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogH3 = N3.frac (1448615730995220025393765600828807620354629026949759) (10011115389982540705129172219940119715441075878595813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P03LogH4 = N3.frac (42368834466092456002835444) (376278852450123281061763371) := rfl
  have hInt19 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376278852450123281061763371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1430159341426077243589881745705731387920153696942259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62230342527269419305625 : Int) * (42368834466092456002835444 : Int) * (1430159341426077243589881745705731387920153696942259 : Int) = (2636627081306111686269122160439461776353618572500 : Int) * 3800796489395184657189529 * 376278852450123281061763371 := rfl
  have hBridge23 : ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH4) = N3.frac (2636627081306111686269122160439461776353618572500) (1430159341426077243589881745705731387920153696942259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1430159341426077243589881745705731387920153696942259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10011115389982540705129172219940119715441075878595813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1430159341426077243589881745705731387920153696942259 + (2636627081306111686269122160439461776353618572500 : Int) * 7) * (10011115389982540705129172219940119715441075878595813 : Int) = (1448615730995220025393765600828807620354629026949759 : Int) * 7 * 1430159341426077243589881745705731387920153696942259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH4)) = N3.frac (1448615730995220025393765600828807620354629026949759) (10011115389982540705129172219940119715441075878595813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10011115389982540705129172219940119715441075878595813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10011115389982540705129172219940119715441075878595813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1448615730995220025393765600828807620354629026949759 : Int) * 10011115389982540705129172219940119715441075878595813 = (1448615730995220025393765600828807620354629026949759 : Int) * 10011115389982540705129172219940119715441075878595813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH4)) = q11EdgeS003G023082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 3 2 q11EdgeS003G023082P03LogH4 q11EdgeS003G023082P03LogH3 q11EdgeS003G023082P03LogH4_exact hBridge32
theorem q11EdgeS003G023082P03LogH2_exact : hsum (q11EdgeS003G023082P03LogY ^ 2) 2 4 = q11EdgeS003G023082P03LogH2 := by
  have hBridge1 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt2 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge6 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge8 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogH2 = N3.frac (38500951494826862275951339615114565508916690186861470771636230004643232313952) (190251061145878728434148051691588769132107559688540532124211243361177634210385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P03LogH3 = N3.frac (1448615730995220025393765600828807620354629026949759) (10011115389982540705129172219940119715441075878595813) := rfl
  have hInt19 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10011115389982540705129172219940119715441075878595813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38050212229175745686829610338317753826421511937708106424842248672235526842077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62230342527269419305625 : Int) * (1448615730995220025393765600828807620354629026949759 : Int) * (38050212229175745686829610338317753826421511937708106424842248672235526842077 : Int) = (90147853130223317824345855359362336499035649830672869358796266481541094375 : Int) * 3800796489395184657189529 * 10011115389982540705129172219940119715441075878595813 := rfl
  have hBridge23 : ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH3) = N3.frac (90147853130223317824345855359362336499035649830672869358796266481541094375) (38050212229175745686829610338317753826421511937708106424842248672235526842077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38050212229175745686829610338317753826421511937708106424842248672235526842077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (190251061145878728434148051691588769132107559688540532124211243361177634210385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38050212229175745686829610338317753826421511937708106424842248672235526842077 + (90147853130223317824345855359362336499035649830672869358796266481541094375 : Int) * 5) * (190251061145878728434148051691588769132107559688540532124211243361177634210385 : Int) = (38500951494826862275951339615114565508916690186861470771636230004643232313952 : Int) * 5 * 38050212229175745686829610338317753826421511937708106424842248672235526842077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH3)) = N3.frac (38500951494826862275951339615114565508916690186861470771636230004643232313952) (190251061145878728434148051691588769132107559688540532124211243361177634210385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (190251061145878728434148051691588769132107559688540532124211243361177634210385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (190251061145878728434148051691588769132107559688540532124211243361177634210385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38500951494826862275951339615114565508916690186861470771636230004643232313952 : Int) * 190251061145878728434148051691588769132107559688540532124211243361177634210385 = (38500951494826862275951339615114565508916690186861470771636230004643232313952 : Int) * 190251061145878728434148051691588769132107559688540532124211243361177634210385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH3)) = q11EdgeS003G023082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 2 3 q11EdgeS003G023082P03LogH3 q11EdgeS003G023082P03LogH2 q11EdgeS003G023082P03LogH3_exact hBridge32
theorem q11EdgeS003G023082P03LogH1_exact : hsum (q11EdgeS003G023082P03LogY ^ 2) 1 5 = q11EdgeS003G023082P03LogH1 := by
  have hBridge1 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt2 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge6 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge8 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogH1 = N3.frac (48686223166960738123600321490498966879371105927348754942083870235663840131229704877760390095114919911) (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P03LogH2 = N3.frac (38500951494826862275951339615114565508916690186861470771636230004643232313952) (190251061145878728434148051691588769132107559688540532124211243361177634210385) := rfl
  have hInt19 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190251061145878728434148051691588769132107559688540532124211243361177634210385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62230342527269419305625 : Int) * (38500951494826862275951339615114565508916690186861470771636230004643232313952 : Int) * (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 : Int) = (479185479829772241522148943609413615004411684805952974126807811677052722672522306242516901967916000 : Int) * 3800796489395184657189529 * 190251061145878728434148051691588769132107559688540532124211243361177634210385 := rfl
  have hBridge23 : ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH2) = N3.frac (479185479829772241522148943609413615004411684805952974126807811677052722672522306242516901967916000) (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 + (479185479829772241522148943609413615004411684805952974126807811677052722672522306242516901967916000 : Int) * 3) * (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 : Int) = (48686223166960738123600321490498966879371105927348754942083870235663840131229704877760390095114919911 : Int) * 3 * 144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH2)) = N3.frac (48686223166960738123600321490498966879371105927348754942083870235663840131229704877760390095114919911) (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48686223166960738123600321490498966879371105927348754942083870235663840131229704877760390095114919911 : Int) * 144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 = (48686223166960738123600321490498966879371105927348754942083870235663840131229704877760390095114919911 : Int) * 144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH2)) = q11EdgeS003G023082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 1 4 q11EdgeS003G023082P03LogH2 q11EdgeS003G023082P03LogH1 q11EdgeS003G023082P03LogH2_exact hBridge32
theorem q11EdgeS003G023082P03LogH0_exact : hsum (q11EdgeS003G023082P03LogY ^ 2) 0 6 = q11EdgeS003G023082P03LogH0 := by
  have hBridge1 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt2 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge6 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge8 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P03LogH0 = N3.frac (552705179160205258262310727474546003196415425530580959070944899596572112657311866258065742826503042261089976220234455200543132) (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P03LogH1 = N3.frac (48686223166960738123600321490498966879371105927348754942083870235663840131229704877760390095114919911) (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733) := rfl
  have hInt19 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62230342527269419305625 : Int) * (48686223166960738123600321490498966879371105927348754942083870235663840131229704877760390095114919911 : Int) * (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 : Int) = (3029760344039046451431541619307967749083889208897133033528497915180885506003998321179228656217679455294257344523999106799375 : Int) * 3800796489395184657189529 * 144621113061392897646234517640668659793100082727628405903871187271960362225671547714553619579441011733 := rfl
  have hBridge23 : ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH1) = N3.frac (3029760344039046451431541619307967749083889208897133033528497915180885506003998321179228656217679455294257344523999106799375) (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 + (3029760344039046451431541619307967749083889208897133033528497915180885506003998321179228656217679455294257344523999106799375 : Int) * 1) * (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 : Int) = (552705179160205258262310727474546003196415425530580959070944899596572112657311866258065742826503042261089976220234455200543132 : Int) * 1 * 549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH1)) = N3.frac (552705179160205258262310727474546003196415425530580959070944899596572112657311866258065742826503042261089976220234455200543132) (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (552705179160205258262310727474546003196415425530580959070944899596572112657311866258065742826503042261089976220234455200543132 : Int) * 549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 = (552705179160205258262310727474546003196415425530580959070944899596572112657311866258065742826503042261089976220234455200543132 : Int) * 549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P03LogY ^ 2) * q11EdgeS003G023082P03LogH1)) = q11EdgeS003G023082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 0 5 q11EdgeS003G023082P03LogH1 q11EdgeS003G023082P03LogH0 q11EdgeS003G023082P03LogH1_exact hBridge32
theorem q11EdgeS003G023082P03LogP0_exact : (q11EdgeS003G023082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P03LogP0 := by
  have hBridge1 : q11EdgeS003G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P03LogP1_exact : (q11EdgeS003G023082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P03LogP1 := by
  have hBridge1 : q11EdgeS003G023082P03LogP1 = N3.frac (62230342527269419305625) (3800796489395184657189529) := rfl
  have hBridge2 : q11EdgeS003G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt4 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge8 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge10 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (62230342527269419305625 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1 * 3800796489395184657189529 := rfl
  have hBridge15 : (q11EdgeS003G023082P03LogP0 * (q11EdgeS003G023082P03LogY ^ 2)) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62230342527269419305625 : Int) * 3800796489395184657189529 = (62230342527269419305625 : Int) * 3800796489395184657189529 := rfl
  have hBridge19 : (q11EdgeS003G023082P03LogP0 * (q11EdgeS003G023082P03LogY ^ 2)) = q11EdgeS003G023082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 0 q11EdgeS003G023082P03LogP0 q11EdgeS003G023082P03LogP1 q11EdgeS003G023082P03LogP0_exact hBridge19
theorem q11EdgeS003G023082P03LogP2_exact : (q11EdgeS003G023082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P03LogP2 := by
  have hBridge1 : q11EdgeS003G023082P03LogP2 = N3.frac (3872615531061276857073933082390993457156640625) (14446053953798760036261431774805367554749027241841) := rfl
  have hBridge2 : q11EdgeS003G023082P03LogP1 = N3.frac (62230342527269419305625) (3800796489395184657189529) := rfl
  have hBridge3 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt4 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge8 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge10 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge9.trans hBridge8
  have hInt11 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14446053953798760036261431774805367554749027241841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62230342527269419305625 : Int) * (62230342527269419305625 : Int) * (14446053953798760036261431774805367554749027241841 : Int) = (3872615531061276857073933082390993457156640625 : Int) * 3800796489395184657189529 * 3800796489395184657189529 := rfl
  have hBridge15 : (q11EdgeS003G023082P03LogP1 * (q11EdgeS003G023082P03LogY ^ 2)) = N3.frac (3872615531061276857073933082390993457156640625) (14446053953798760036261431774805367554749027241841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14446053953798760036261431774805367554749027241841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14446053953798760036261431774805367554749027241841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3872615531061276857073933082390993457156640625 : Int) * 14446053953798760036261431774805367554749027241841 = (3872615531061276857073933082390993457156640625 : Int) * 14446053953798760036261431774805367554749027241841 := rfl
  have hBridge19 : (q11EdgeS003G023082P03LogP1 * (q11EdgeS003G023082P03LogY ^ 2)) = q11EdgeS003G023082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 1 q11EdgeS003G023082P03LogP1 q11EdgeS003G023082P03LogP2 q11EdgeS003G023082P03LogP1_exact hBridge19
theorem q11EdgeS003G023082P03LogP3_exact : (q11EdgeS003G023082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P03LogP3 := by
  have hBridge1 : q11EdgeS003G023082P03LogP3 = N3.frac (240994190974366624029019998510427176399019142958374419679045166015625) (54906511153211754237849365567558086329612571338684136255183620017655882889) := rfl
  have hBridge2 : q11EdgeS003G023082P03LogP2 = N3.frac (3872615531061276857073933082390993457156640625) (14446053953798760036261431774805367554749027241841) := rfl
  have hBridge3 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt4 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge8 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge10 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge9.trans hBridge8
  have hInt11 : (14446053953798760036261431774805367554749027241841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54906511153211754237849365567558086329612571338684136255183620017655882889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3872615531061276857073933082390993457156640625 : Int) * (62230342527269419305625 : Int) * (54906511153211754237849365567558086329612571338684136255183620017655882889 : Int) = (240994190974366624029019998510427176399019142958374419679045166015625 : Int) * 14446053953798760036261431774805367554749027241841 * 3800796489395184657189529 := rfl
  have hBridge15 : (q11EdgeS003G023082P03LogP2 * (q11EdgeS003G023082P03LogY ^ 2)) = N3.frac (240994190974366624029019998510427176399019142958374419679045166015625) (54906511153211754237849365567558086329612571338684136255183620017655882889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54906511153211754237849365567558086329612571338684136255183620017655882889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54906511153211754237849365567558086329612571338684136255183620017655882889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240994190974366624029019998510427176399019142958374419679045166015625 : Int) * 54906511153211754237849365567558086329612571338684136255183620017655882889 = (240994190974366624029019998510427176399019142958374419679045166015625 : Int) * 54906511153211754237849365567558086329612571338684136255183620017655882889 := rfl
  have hBridge19 : (q11EdgeS003G023082P03LogP2 * (q11EdgeS003G023082P03LogY ^ 2)) = q11EdgeS003G023082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 2 q11EdgeS003G023082P03LogP2 q11EdgeS003G023082P03LogP3 q11EdgeS003G023082P03LogP2_exact hBridge19
theorem q11EdgeS003G023082P03LogP4_exact : (q11EdgeS003G023082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P03LogP4 := by
  have hBridge1 : q11EdgeS003G023082P03LogP4 = N3.frac (14997151051417015377794515793456986976248329517317173365168757929884614267975317535400390625) (208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281) := rfl
  have hBridge2 : q11EdgeS003G023082P03LogP3 = N3.frac (240994190974366624029019998510427176399019142958374419679045166015625) (54906511153211754237849365567558086329612571338684136255183620017655882889) := rfl
  have hBridge3 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt4 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge8 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge10 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge9.trans hBridge8
  have hInt11 : (54906511153211754237849365567558086329612571338684136255183620017655882889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240994190974366624029019998510427176399019142958374419679045166015625 : Int) * (62230342527269419305625 : Int) * (208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281 : Int) = (14997151051417015377794515793456986976248329517317173365168757929884614267975317535400390625 : Int) * 54906511153211754237849365567558086329612571338684136255183620017655882889 * 3800796489395184657189529 := rfl
  have hBridge15 : (q11EdgeS003G023082P03LogP3 * (q11EdgeS003G023082P03LogY ^ 2)) = N3.frac (14997151051417015377794515793456986976248329517317173365168757929884614267975317535400390625) (208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14997151051417015377794515793456986976248329517317173365168757929884614267975317535400390625 : Int) * 208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281 = (14997151051417015377794515793456986976248329517317173365168757929884614267975317535400390625 : Int) * 208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281 := rfl
  have hBridge19 : (q11EdgeS003G023082P03LogP3 * (q11EdgeS003G023082P03LogY ^ 2)) = q11EdgeS003G023082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 3 q11EdgeS003G023082P03LogP3 q11EdgeS003G023082P03LogP4 q11EdgeS003G023082P03LogP3_exact hBridge19
theorem q11EdgeS003G023082P03LogP5_exact : (q11EdgeS003G023082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P03LogP5 := by
  have hBridge1 : q11EdgeS003G023082P03LogP5 = N3.frac (933277846862879577698805038604334830462317836623657769920014841396798506805788602222004634408376068973541259765625) (793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649) := rfl
  have hBridge2 : q11EdgeS003G023082P03LogP4 = N3.frac (14997151051417015377794515793456986976248329517317173365168757929884614267975317535400390625) (208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281) := rfl
  have hBridge3 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt4 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge8 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge10 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge9.trans hBridge8
  have hInt11 : (208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14997151051417015377794515793456986976248329517317173365168757929884614267975317535400390625 : Int) * (62230342527269419305625 : Int) * (793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649 : Int) = (933277846862879577698805038604334830462317836623657769920014841396798506805788602222004634408376068973541259765625 : Int) * 208688474836064787368303777259262135343578762954730744450030573264012066703710747062847935901069281 * 3800796489395184657189529 := rfl
  have hBridge15 : (q11EdgeS003G023082P03LogP4 * (q11EdgeS003G023082P03LogY ^ 2)) = N3.frac (933277846862879577698805038604334830462317836623657769920014841396798506805788602222004634408376068973541259765625) (793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (933277846862879577698805038604334830462317836623657769920014841396798506805788602222004634408376068973541259765625 : Int) * 793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649 = (933277846862879577698805038604334830462317836623657769920014841396798506805788602222004634408376068973541259765625 : Int) * 793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649 := rfl
  have hBridge19 : (q11EdgeS003G023082P03LogP4 * (q11EdgeS003G023082P03LogY ^ 2)) = q11EdgeS003G023082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 4 q11EdgeS003G023082P03LogP4 q11EdgeS003G023082P03LogP5 q11EdgeS003G023082P03LogP4_exact hBridge19
theorem q11EdgeS003G023082P03LogP6_exact : (q11EdgeS003G023082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P03LogP6 := by
  have hBridge1 : q11EdgeS003G023082P03LogP6 = N3.frac (58078200083389491591206740091352819815559543948570007983018679043865836610085185341429554097755844590751086558568646082937717437744140625) (3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321) := rfl
  have hBridge2 : q11EdgeS003G023082P03LogP5 = N3.frac (933277846862879577698805038604334830462317836623657769920014841396798506805788602222004634408376068973541259765625) (793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649) := rfl
  have hBridge3 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hInt4 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge8 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge10 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge9.trans hBridge8
  have hInt11 : (793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (933277846862879577698805038604334830462317836623657769920014841396798506805788602222004634408376068973541259765625 : Int) * (62230342527269419305625 : Int) * (3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321 : Int) = (58078200083389491591206740091352819815559543948570007983018679043865836610085185341429554097755844590751086558568646082937717437744140625 : Int) * 793182422534150377793476458665567150717650124562314323286315153941401482180819434252361492309214087742850965188615376758649 * 3800796489395184657189529 := rfl
  have hBridge15 : (q11EdgeS003G023082P03LogP5 * (q11EdgeS003G023082P03LogY ^ 2)) = N3.frac (58078200083389491591206740091352819815559543948570007983018679043865836610085185341429554097755844590751086558568646082937717437744140625) (3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58078200083389491591206740091352819815559543948570007983018679043865836610085185341429554097755844590751086558568646082937717437744140625 : Int) * 3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321 = (58078200083389491591206740091352819815559543948570007983018679043865836610085185341429554097755844590751086558568646082937717437744140625 : Int) * 3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321 := rfl
  have hBridge19 : (q11EdgeS003G023082P03LogP5 * (q11EdgeS003G023082P03LogY ^ 2)) = q11EdgeS003G023082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03LogY ^ 2) 5 q11EdgeS003G023082P03LogP5 q11EdgeS003G023082P03LogP6 q11EdgeS003G023082P03LogP5_exact hBridge19
def q11EdgeS003G023082P03LogPositive : QI := ⟨((1241315578399 : Rat) / 1099511627776), ((1241315578413 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P03LogPositive_exact : logPos q11EdgeS003G023082P03LogArgument q11EdgeS003G023082P03LogK = q11EdgeS003G023082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P03LogArgument q11EdgeS003G023082P03LogK q11EdgeS003G023082P03LogDown q11EdgeS003G023082P03LogUp q11EdgeS003G023082P03LogY q11EdgeS003G023082P03LogH0 q11EdgeS003G023082P03LogP6 q11EdgeS003G023082P03LogPositive
    q11EdgeS003G023082P03LogDown_exact q11EdgeS003G023082P03LogUp_exact q11EdgeS003G023082P03LogY_exact q11EdgeS003G023082P03LogH0_exact q11EdgeS003G023082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P03LogDown = N3.frac (850051525701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082P03LogUp = N3.frac (425025762851) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G023082P03LogY = N3.frac (-249460102075) (1949563153477) := rfl
  have hBridge7 : q11EdgeS003G023082P03LogH0 = N3.frac (552705179160205258262310727474546003196415425530580959070944899596572112657311866258065742826503042261089976220234455200543132) (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757) := rfl
  have hBridge8 : q11EdgeS003G023082P03LogP6 = N3.frac (58078200083389491591206740091352819815559543948570007983018679043865836610085185341429554097755844590751086558568646082937717437744140625) (3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (850051525701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 850051525700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1949563153477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949563153476 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-249460102075 : Int) * 1 < (0 : Int) * 1949563153477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249460102074 rfl
  have hBridge16 : q11EdgeS003G023082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082P03LogY) = N3.frac (249460102075) (1949563153477) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-249460102075) (1949563153477))
  have hInt18 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-249460102075 : Int) * (552705179160205258262310727474546003196415425530580959070944899596572112657311866258065742826503042261089976220234455200543132 : Int) * (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 : Int) = (-137877890410685966504067771201167752921661068326963287083889311820061505543591417651845828497560147937749544268659009874759504304160198900 : Int) * 1949563153477 * 549675418816166211810879185855238035447331536321683826037416401681391227151307867936886514170285362805795718875710456093743757 := rfl
  have hBridge22 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0) = N3.frac (-137877890410685966504067771201167752921661068326963287083889311820061505543591417651845828497560147937749544268659009874759504304160198900) (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-137877890410685966504067771201167752921661068326963287083889311820061505543591417651845828497560147937749544268659009874759504304160198900 : Int) * (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 : Int) = (-275755780821371933008135542402335505843322136653926574167778623640123011087182835303691656995120295875499088537318019749519008608320397800 : Int) * 1 * 1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) = N3.frac (-275755780821371933008135542402335505843322136653926574167778623640123011087182835303691656995120295875499088537318019749519008608320397800) (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5877396713565002185304789778405822933583366164711334925507576653902972651045512957799040987588768118950082476610062340532511212149126916628191616745094214588117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249460102075 : Int) * (58078200083389491591206740091352819815559543948570007983018679043865836610085185341429554097755844590751086558568646082937717437744140625 : Int) * (5877396713565002185304789778405822933583366164711334925507576653902972651045512957799040987588768118950082476610062340532511212149126916628191616745094214588117 : Int) = (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875 : Int) * 1949563153477 * 3014724967017766762253387250395451649749525055668105086490568550280233703494621536495620521547863461375006611819250046471682028133886560590082986321 := rfl
  have hBridge32 : ((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) = N3.frac (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875) (5877396713565002185304789778405822933583366164711334925507576653902972651045512957799040987588768118950082476610062340532511212149126916628191616745094214588117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1949563153477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-249460102075 : Int) * (-249460102075 : Int) * (3800796489395184657189529 : Int) = (62230342527269419305625 : Int) * 1949563153477 * 1949563153477 := rfl
  have hBridge37 : (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) = N3.frac (62230342527269419305625) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082P03LogY ^ 2) = (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogY) := pow_two q11EdgeS003G023082P03LogY
  have hBridge39 : (q11EdgeS003G023082P03LogY ^ 2) = N3.frac (62230342527269419305625) (3800796489395184657189529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3800796489395184657189529 - (62230342527269419305625 : Int) * 1) * (3800796489395184657189529 : Int) = (3738566146867915237883904 : Int) * 1 * 3800796489395184657189529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2)) = N3.frac (3738566146867915237883904) (3800796489395184657189529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5877396713565002185304789778405822933583366164711334925507576653902972651045512957799040987588768118950082476610062340532511212149126916628191616745094214588117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3800796489395184657189529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5781166249325650254459840397228650403384969123271511759471254345865153040172426219584795837032507163966888379461784920276225091614368337643369890001042634964992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3738566146867915237883904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875 : Int) * 3800796489395184657189529 * (5781166249325650254459840397228650403384969123271511759471254345865153040172426219584795837032507163966888379461784920276225091614368337643369890001042634964992 : Int) = (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875 : Int) * 5877396713565002185304789778405822933583366164711334925507576653902972651045512957799040987588768118950082476610062340532511212149126916628191616745094214588117 * (3738566146867915237883904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))) = N3.frac (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875) (5781166249325650254459840397228650403384969123271511759471254345865153040172426219584795837032507163966888379461784920276225091614368337643369890001042634964992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5781166249325650254459840397228650403384969123271511759471254345865153040172426219584795837032507163966888379461784920276225091614368337643369890001042634964992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875 : Int) * (2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496 : Int) = (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875 : Int) * 1 * 5781166249325650254459840397228650403384969123271511759471254345865153040172426219584795837032507163966888379461784920276225091614368337643369890001042634964992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2)))) = N3.frac (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875) (2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G023082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G023082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G023082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((425025762851 : Int) * 1099511627776 - (850051525701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G023082P03LogUp - q11EdgeS003G023082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (850051525701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (850051525701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (850051525701 : Int) = (1 : Int) * 1099511627776 * (850051525701 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082P03LogUp - q11EdgeS003G023082P03LogDown) / q11EdgeS003G023082P03LogDown) = N3.frac (1) (850051525701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13627034730553318456941052364896104522264570076282849147325099529539289308977861803307018758719481172207665465874207312079673430233868224445086169288171925274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-275755780821371933008135542402335505843322136653926574167778623640123011087182835303691656995120295875499088537318019749519008608320397800 : Int) * 2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496 - (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875 : Int) * 1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089) * (13627034730553318456941052364896104522264570076282849147325099529539289308977861803307018758719481172207665465874207312079673430233868224445086169288171925274624 : Int) = (-3506568799326498172196363173097385062304707174948050957108530842040310665759112829660589922934731876646207935051541705701326494327573745039587658679664586232925 : Int) * 1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 * 2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) = N3.frac (-3506568799326498172196363173097385062304707174948050957108530842040310665759112829660589922934731876646207935051541705701326494327573745039587658679664586232925) (13627034730553318456941052364896104522264570076282849147325099529539289308977861803307018758719481172207665465874207312079673430233868224445086169288171925274624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13627034730553318456941052364896104522264570076282849147325099529539289308977861803307018758719481172207665465874207312079673430233868224445086169288171925274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6497876515652331570120359594772388707287106550351547788298177494783062605370455648091802005157223306754906399666885047950588908307012665007155499118886912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3506568799326498172196363173097385062304707174948050957108530842040310665759112829660589922934731876646207935051541705701326494327573745039587658679664586232925 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13627034730553318456941052364896104522264570076282849147325099529539289308977861803307018758719481172207665465874207312079673430233868224445086169288171925274624) * (6497876515652331570120359594772388707287106550351547788298177494783062605370455648091802005157223306754906399666885047950588908307012665007155499118886912000000000000000000000 : Int) = (7335907271587598438843100942038886899215630732146476695232592697247140145111842785010880192567784366564499736982201843758488458715250252146283931130385267667871973511230409983 : Int) * 13627034730553318456941052364896104522264570076282849147325099529539289308977861803307018758719481172207665465874207312079673430233868224445086169288171925274624 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) + ((q11EdgeS003G023082P03LogK : Rat) * L2.lo)) = N3.frac (7335907271587598438843100942038886899215630732146476695232592697247140145111842785010880192567784366564499736982201843758488458715250252146283931130385267667871973511230409983) (6497876515652331570120359594772388707287106550351547788298177494783062605370455648091802005157223306754906399666885047950588908307012665007155499118886912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-275755780821371933008135542402335505843322136653926574167778623640123011087182835303691656995120295875499088537318019749519008608320397800 : Int) * 2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496 + (14488193721134616084324787555616869256028566506650722741727404540914435003357122309718310291647907520036602653817694917744191907887160778045654296875 : Int) * 1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089) * (95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368 : Int) = (-24545981594329266419779657550116259457462236853738471310320768193328165960613437097402559388101714657274693649038376164757317595721899549356560999406638920036725 : Int) * 1071626942896035702045394748311800237605173978296013084984052201055735205833666590439917930574895578080642146423596249800901030027701593089 * 2890583124662825127229920198614325201692484561635755879735627172932576520086213109792397918516253581983444189730892460138112545807184168821684945000521317482496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) = N3.frac (-24545981594329266419779657550116259457462236853738471310320768193328165960613437097402559388101714657274693649038376164757317595721899549356560999406638920036725) (95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (850051525701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24545981594329266419779657550116259457462236853738471310320768193328165960613437097402559388101714657274693649038376164757317595721899549356560999406638920036725 : Int) * 850051525701 + (1 : Int) * 95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368) * (95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368 : Int) = (-24545981594217050583174682424945464894380256919715784795189727522676564945510261188653358896296280173105717192225359845499264371966242615314919739121946083651957 : Int) * 95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368 * 850051525701 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) + ((q11EdgeS003G023082P03LogUp - q11EdgeS003G023082P03LogDown) / q11EdgeS003G023082P03LogDown)) = N3.frac (-24545981594217050583174682424945464894380256919715784795189727522676564945510261188653358896296280173105717192225359845499264371966242615314919739121946083651957) (95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45485135609566320990842517163406720951009745852460834518087242463481438237593189536642614036100563147284344797668195335654122358149088655050088493832208384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24545981594217050583174682424945464894380256919715784795189727522676564945510261188653358896296280173105717192225359845499264371966242615314919739121946083651957 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368) * (45485135609566320990842517163406720951009745852460834518087242463481438237593189536642614036100563147284344797668195335654122358149088655050088493832208384000000000000000000000 : Int) = (51351350901622659354642603903081477722834051602509619058801960007760148406065568568364278096103635725035835686988541964585084687256929387977073083317102551051254521046257755399 : Int) * 95389243113873229198587366554272731655851990533979944031275696706775025162845032623149131311036368205453658261119451184557714011637077571115603185017203476922368 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) + ((q11EdgeS003G023082P03LogUp - q11EdgeS003G023082P03LogDown) / q11EdgeS003G023082P03LogDown)) + ((q11EdgeS003G023082P03LogK : Rat) * L2.hi)) = N3.frac (51351350901622659354642603903081477722834051602509619058801960007760148406065568568364278096103635725035835686988541964585084687256929387977073083317102551051254521046257755399) (45485135609566320990842517163406720951009745852460834518087242463481438237593189536642614036100563147284344797668195335654122358149088655050088493832208384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6497876515652331570120359594772388707287106550351547788298177494783062605370455648091802005157223306754906399666885047950588908307012665007155499118886912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1241315578399 : Int) * 6497876515652331570120359594772388707287106550351547788298177494783062605370455648091802005157223306754906399666885047950588908307012665007155499118886912000000000000000000000 ≤ (7335907271587598438843100942038886899215630732146476695232592697247140145111842785010880192567784366564499736982201843758488458715250252146283931130385267667871973511230409983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4822535510132306617898617906788830220130082022195654664811252098664073645062487718794296141828133470818540948053950771520776281379426924147543313160363045302502297000170487808 rfl
  have hInt115 : (7335907271587598438843100942038886899215630732146476695232592697247140145111842785010880192567784366564499736982201843758488458715250252146283931130385267667871973511230409983 : Int) * 1099511627776 < ((1241315578399 : Int)+1) * 6497876515652331570120359594772388707287106550351547788298177494783062605370455648091802005157223306754906399666885047950588908307012665007155499118886912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1675341005520024952221741687983558487157024528155893123486925396118988960307967929297505863329089835936365451612934276429812626927585740859612185958523866697497702999829512191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) + ((q11EdgeS003G023082P03LogK : Rat) * L2.lo))) = N3.frac (1241315578399) 1099511627776 := root129_rdn_cert (1241315578399 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45485135609566320990842517163406720951009745852460834518087242463481438237593189536642614036100563147284344797668195335654122358149088655050088493832208384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1241315578413 : Int)-1) * 45485135609566320990842517163406720951009745852460834518087242463481438237593189536642614036100563147284344797668195335654122358149088655050088493832208384000000000000000000000 < (51351350901622659354642603903081477722834051602509619058801960007760148406065568568364278096103635725035835686988541964585084687256929387977073083317102551051254521046257755399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2619485526506932300075175677808453099993764645335454117065072612841175959676636428210287055700042583303997008134027558620910135995326052989050826011192234450115232018542362623 rfl
  have hInt119 : (51351350901622659354642603903081477722834051602509619058801960007760148406065568568364278096103635725035835686988541964585084687256929387977073083317102551051254521046257755399 : Int) * 1099511627776 ≤ (1241315578413 : Int) * 45485135609566320990842517163406720951009745852460834518087242463481438237593189536642614036100563147284344797668195335654122358149088655050088493832208384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42865650083059388690767341485598267851015981207125380401022169850640262277916553108432326980400520563980347789534167777033212222153762602061037667821016149549884767981457637376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) + ((q11EdgeS003G023082P03LogUp - q11EdgeS003G023082P03LogDown) / q11EdgeS003G023082P03LogDown)) + ((q11EdgeS003G023082P03LogK : Rat) * L2.hi))) = N3.frac (1241315578413) 1099511627776 := root129_rup_cert (1241315578413 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082P03LogPositive.lo = N3.frac (1241315578399) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G023082P03LogPositive.hi = N3.frac (1241315578413) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1241315578399 : Int) * 1099511627776 = (1241315578399 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) + ((q11EdgeS003G023082P03LogK : Rat) * L2.lo))) = q11EdgeS003G023082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1241315578413 : Int) * 1099511627776 = (1241315578413 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082P03LogY * q11EdgeS003G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P03LogY) * q11EdgeS003G023082P03LogP6) / ((1 : Rat) - (q11EdgeS003G023082P03LogY ^ 2))))) + ((q11EdgeS003G023082P03LogUp - q11EdgeS003G023082P03LogDown) / q11EdgeS003G023082P03LogDown)) + ((q11EdgeS003G023082P03LogK : Rat) * L2.hi))) = q11EdgeS003G023082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082P03LogValue : QI := ⟨((1241315578399 : Rat) / 1099511627776), ((1241315578413 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P03LogValue_exact : logI q11EdgeS003G023082P03LogArgument = q11EdgeS003G023082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P03LogArgument q11EdgeS003G023082P03LogK q11EdgeS003G023082P03LogPositive q11EdgeS003G023082P03LogValue q11EdgeS003G023082P03LogK_exact q11EdgeS003G023082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P03LogArgument = N3.frac (5042397359726166027423485721346591044816721) (1630540726431065227535779859577819001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1630540726431065227535779859577819001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1630540726431065227535779859577819001562499 rfl
  have hInt7 : (0 : Int) * 1630540726431065227535779859577819001562500 < (5042397359726166027423485721346591044816721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5042397359726166027423485721346591044816720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P03LogPositive.lo = N3.frac (1241315578399) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G023082P03LogPositive.hi = N3.frac (1241315578413) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082P03LogValue.lo = N3.frac (1241315578399) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G023082P03LogValue.hi = N3.frac (1241315578413) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1241315578399 : Int) * 1099511627776 = (1241315578399 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G023082P03LogPositive.lo = q11EdgeS003G023082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1241315578413 : Int) * 1099511627776 = (1241315578413 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082P03LogPositive.hi = q11EdgeS003G023082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P03AtanMagnitude : Rat := ((2205876747174426760311 : Rat) / 420125143262500000000)
def q11EdgeS003G023082P03AtanReduced : Rat := ((420125143262500000000 : Rat) / 2205876747174426760311)
def q11EdgeS003G023082P03AtanRatio : Rat := ((-525376174124426760311 : Rat) / 9243632131960207041244)
def q11EdgeS003G023082P03AtanDown : Rat := ((-31246224653 : Rat) / 549755813888)
def q11EdgeS003G023082P03AtanUp : Rat := ((-62492449305 : Rat) / 1099511627776)
def q11EdgeS003G023082P03AtanIndex : Nat := 1
theorem q11EdgeS003G023082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P03AtanArgument = q11EdgeS003G023082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P03AtanArgument = N3.frac (2205876747174426760311) (420125143262500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (420125143262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420125143262499999999 rfl
  have hInt5 : (0 : Int) * 420125143262500000000 ≤ (2205876747174426760311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2205876747174426760311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P03AtanMagnitude = N3.frac (2205876747174426760311) (420125143262500000000) := rfl
  have hInt8 : (420125143262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (420125143262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2205876747174426760311 : Int) * 420125143262500000000 = (2205876747174426760311 : Int) * 420125143262500000000 := rfl
  have hBridge11 : q11EdgeS003G023082P03AtanArgument = q11EdgeS003G023082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P03AtanMagnitude = q11EdgeS003G023082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P03AtanMagnitude = N3.frac (2205876747174426760311) (420125143262500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (420125143262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420125143262499999999 rfl
  have hInt5 : (1 : Int) * 420125143262500000000 < (2205876747174426760311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785751603911926760310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (420125143262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 420125143262500000000 * (2205876747174426760311 : Int) = (420125143262500000000 : Int) * 1 * (2205876747174426760311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P03AtanMagnitude) = N3.frac (420125143262500000000) (2205876747174426760311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P03AtanReduced = N3.frac (420125143262500000000) (2205876747174426760311) := rfl
  have hInt14 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (420125143262500000000 : Int) * 2205876747174426760311 = (420125143262500000000 : Int) * 2205876747174426760311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P03AtanMagnitude) = q11EdgeS003G023082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P03AtanIndex_exact : atIdx q11EdgeS003G023082P03AtanReduced = q11EdgeS003G023082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P03AtanReduced = N3.frac (420125143262500000000) (2205876747174426760311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2205876747174426760311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2205876747174426760310 rfl
  have hInt12 : (1 : Int) * 2205876747174426760311 ≤ (420125143262500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1155124398925573239689 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2205876747174426760311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2205876747174426760310 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (420125143262500000000 : Int) * 8 < (3 : Int) * 2205876747174426760311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3256629095423280280932 rfl
  have hBridge25 : q11EdgeS003G023082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P03AtanIndex]
theorem q11EdgeS003G023082P03AtanRatio_exact : (q11EdgeS003G023082P03AtanReduced - (q11EdgeS003G023082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P03AtanReduced * ((q11EdgeS003G023082P03AtanIndex : Rat) / 4)) = q11EdgeS003G023082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P03AtanReduced = N3.frac (420125143262500000000) (2205876747174426760311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8823506988697707041244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((420125143262500000000 : Int) * 4 - (1 : Int) * 2205876747174426760311) * (8823506988697707041244 : Int) = (-525376174124426760311 : Int) * 2205876747174426760311 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P03AtanReduced - ((q11EdgeS003G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-525376174124426760311) (8823506988697707041244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (420125143262500000000 : Int) * (1 : Int) * (2205876747174426760311 : Int) = (105031285815625000000 : Int) * 2205876747174426760311 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P03AtanReduced * ((q11EdgeS003G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (105031285815625000000) (2205876747174426760311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2205876747174426760311 + (105031285815625000000 : Int) * 1) * (2205876747174426760311 : Int) = (2310908032990051760311 : Int) * 1 * 2205876747174426760311 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P03AtanReduced * ((q11EdgeS003G023082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2310908032990051760311) (2205876747174426760311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8823506988697707041244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2205876747174426760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9243632131960207041244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2310908032990051760311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-525376174124426760311 : Int) * 2205876747174426760311 * (9243632131960207041244 : Int) = (-525376174124426760311 : Int) * 8823506988697707041244 * (2310908032990051760311 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P03AtanReduced - ((q11EdgeS003G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P03AtanReduced * ((q11EdgeS003G023082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-525376174124426760311) (9243632131960207041244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P03AtanRatio = N3.frac (-525376174124426760311) (9243632131960207041244) := rfl
  have hInt35 : (9243632131960207041244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9243632131960207041244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-525376174124426760311 : Int) * 9243632131960207041244 = (-525376174124426760311 : Int) * 9243632131960207041244 := rfl
  have hBridge38 : ((q11EdgeS003G023082P03AtanReduced - ((q11EdgeS003G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P03AtanReduced * ((q11EdgeS003G023082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P03AtanDown_exact : rdn q11EdgeS003G023082P03AtanRatio = q11EdgeS003G023082P03AtanDown := by
  have hBridge1 : q11EdgeS003G023082P03AtanRatio = N3.frac (-525376174124426760311) (9243632131960207041244) := rfl
  have hInt2 : 0 < (9243632131960207041244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-62492449306 : Int) * 9243632131960207041244 ≤ (-525376174124426760311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3560262141763119178328 rfl
  have hInt4 : (-525376174124426760311 : Int) * 1099511627776 < ((-62492449306 : Int)+1) * 9243632131960207041244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5683369990197087862915 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P03AtanRatio) = N3.frac (-62492449306) 1099511627776 := root129_rdn_cert (-62492449306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62492449306 : Int) * 549755813888 = (-31246224653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P03AtanRatio) = q11EdgeS003G023082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P03AtanUp_exact : rup q11EdgeS003G023082P03AtanRatio = q11EdgeS003G023082P03AtanUp := by
  have hBridge1 : q11EdgeS003G023082P03AtanRatio = N3.frac (-525376174124426760311) (9243632131960207041244) := rfl
  have hInt2 : 0 < (9243632131960207041244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-62492449305 : Int)-1) * 9243632131960207041244 < (-525376174124426760311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3560262141763119178327 rfl
  have hInt4 : (-525376174124426760311 : Int) * 1099511627776 ≤ (-62492449305 : Int) * 9243632131960207041244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5683369990197087862916 rfl
  have hBridge5 : (rup q11EdgeS003G023082P03AtanRatio) = N3.frac (-62492449305) 1099511627776 := root129_rup_cert (-62492449305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P03AtanUp = N3.frac (-62492449305) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62492449305 : Int) * 1099511627776 = (-62492449305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P03AtanRatio) = q11EdgeS003G023082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P03AtanH0 : Rat := ((1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G023082P03AtanH1 : Rat := ((1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G023082P03AtanH2 : Rat := ((2726800955433554626828255806601038511121600010601265121876980774137140091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G023082P03AtanH3 : Rat := ((9020380535607823903631367326228126772755578368175 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G023082P03AtanH4 : Rat := ((3315759064944638525708303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G023082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P03AtanP1 : Rat := ((976326555065744970409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G023082P03AtanP2 : Rat := ((953213542126545145940314223124080285627281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G023082P03AtanP3 : Rat := ((930647693826426192508447006633483187889353754660860857348127929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G023082P03AtanP4 : Rat := ((908616056893434857585361356395221174416093451360738023955355519516673635903651452961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G023082P03AtanP5 : Rat := ((887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G023082P03AtanP6 : Rat := ((866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G023082P03AtanH6_exact : hsum (-q11EdgeS003G023082P03AtanDown ^ 2) 6 0 = q11EdgeS003G023082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge8 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (-976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P03AtanH5_exact : hsum (-q11EdgeS003G023082P03AtanDown ^ 2) 5 1 = q11EdgeS003G023082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge8 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (-976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-976326555065744970409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH6)) = q11EdgeS003G023082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P03AtanDown ^ 2) 5 0 q11EdgeS003G023082P03AtanH6 q11EdgeS003G023082P03AtanH5 q11EdgeS003G023082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be16b38378471a85 : q11EdgeS003G023082P03AtanH4 = N3.frac (3315759064944638525708303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanH4_exact : hsum (-q11EdgeS003G023082P03AtanDown ^ 2) 4 2 = q11EdgeS003G023082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge8 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (-976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P03AtanH4 = N3.frac (3315759064944638525708303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be16b38378471a85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-976326555065744970409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-976326555065744970409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH5) = N3.frac (-976326555065744970409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-976326555065744970409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315759064944638525708303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH5)) = N3.frac (3315759064944638525708303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315759064944638525708303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315759064944638525708303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH5)) = q11EdgeS003G023082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P03AtanDown ^ 2) 4 1 q11EdgeS003G023082P03AtanH5 q11EdgeS003G023082P03AtanH4 q11EdgeS003G023082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26762af431e43800 : q11EdgeS003G023082P03AtanH3 = N3.frac (9020380535607823903631367326228126772755578368175) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanH3_exact : hsum (-q11EdgeS003G023082P03AtanDown ^ 2) 3 3 = q11EdgeS003G023082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge8 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (-976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P03AtanH3 = N3.frac (9020380535607823903631367326228126772755578368175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_26762af431e43800
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P03AtanH4 = N3.frac (3315759064944638525708303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be16b38378471a85
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-976326555065744970409 : Int) * (3315759064944638525708303 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3237263625305414679133225171982058766500605927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH4) = N3.frac (-3237263625305414679133225171982058766500605927) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3237263625305414679133225171982058766500605927 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9020380535607823903631367326228126772755578368175 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH4)) = N3.frac (9020380535607823903631367326228126772755578368175) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9020380535607823903631367326228126772755578368175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9020380535607823903631367326228126772755578368175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH4)) = q11EdgeS003G023082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P03AtanDown ^ 2) 3 2 q11EdgeS003G023082P03AtanH4 q11EdgeS003G023082P03AtanH3 q11EdgeS003G023082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7af0dad80a0a7b1 : q11EdgeS003G023082P03AtanH2 = N3.frac (2726800955433554626828255806601038511121600010601265121876980774137140091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanH2_exact : hsum (-q11EdgeS003G023082P03AtanDown ^ 2) 2 4 = q11EdgeS003G023082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge8 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (-976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P03AtanH2 = N3.frac (2726800955433554626828255806601038511121600010601265121876980774137140091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7af0dad80a0a7b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P03AtanH3 = N3.frac (9020380535607823903631367326228126772755578368175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_26762af431e43800
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-976326555065744970409 : Int) * (9020380535607823903631367326228126772755578368175 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1258119579101726599181502972132713609807828475641590793475763697476225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH3) = N3.frac (-1258119579101726599181502972132713609807828475641590793475763697476225) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1258119579101726599181502972132713609807828475641590793475763697476225 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2726800955433554626828255806601038511121600010601265121876980774137140091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH3)) = N3.frac (2726800955433554626828255806601038511121600010601265121876980774137140091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2726800955433554626828255806601038511121600010601265121876980774137140091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2726800955433554626828255806601038511121600010601265121876980774137140091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH3)) = q11EdgeS003G023082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P03AtanDown ^ 2) 2 3 q11EdgeS003G023082P03AtanH3 q11EdgeS003G023082P03AtanH2 q11EdgeS003G023082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d491fdf31bf3a89d : q11EdgeS003G023082P03AtanH1 = N3.frac (1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanH1_exact : hsum (-q11EdgeS003G023082P03AtanDown ^ 2) 1 5 = q11EdgeS003G023082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge8 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (-976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P03AtanH1 = N3.frac (1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d491fdf31bf3a89d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P03AtanH2 = N3.frac (2726800955433554626828255806601038511121600010601265121876980774137140091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7af0dad80a0a7b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-976326555065744970409 : Int) * (2726800955433554626828255806601038511121600010601265121876980774137140091 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2662248183168424368341753545024046904515748628220655665181522034750312962132324692790682567219 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH2) = N3.frac (-2662248183168424368341753545024046904515748628220655665181522034750312962132324692790682567219) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2662248183168424368341753545024046904515748628220655665181522034750312962132324692790682567219 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH2)) = N3.frac (1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH2)) = q11EdgeS003G023082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P03AtanDown ^ 2) 1 4 q11EdgeS003G023082P03AtanH2 q11EdgeS003G023082P03AtanH1 q11EdgeS003G023082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f422da8e312c222d : q11EdgeS003G023082P03AtanH0 = N3.frac (1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanH0_exact : hsum (-q11EdgeS003G023082P03AtanDown ^ 2) 0 6 = q11EdgeS003G023082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge8 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (-976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P03AtanH0 = N3.frac (1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f422da8e312c222d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P03AtanH1 = N3.frac (1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d491fdf31bf3a89d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-976326555065744970409 : Int) * (1374048146062730652175324580509570089460508650546965699964747639256914744669921154814196600028621 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1341519692939899386234673440280732695999592243009110511554044465689006638478387199838325988394278905692645096198075989 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH1) = N3.frac (-1341519692939899386234673440280732695999592243009110511554044465689006638478387199838325988394278905692645096198075989) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1341519692939899386234673440280732695999592243009110511554044465689006638478387199838325988394278905692645096198075989 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH1)) = N3.frac (1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P03AtanDown ^ 2)) * q11EdgeS003G023082P03AtanH1)) = q11EdgeS003G023082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P03AtanDown ^ 2) 0 5 q11EdgeS003G023082P03AtanH1 q11EdgeS003G023082P03AtanH0 q11EdgeS003G023082P03AtanH1_exact hBridge33
theorem q11EdgeS003G023082P03AtanP0_exact : (q11EdgeS003G023082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d5f4be62e48a200c : q11EdgeS003G023082P03AtanP1 = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanP1_exact : (q11EdgeS003G023082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P03AtanP1 = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5f4be62e48a200c
  have hBridge2 : q11EdgeS003G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge10 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (976326555065744970409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P03AtanP0 * (q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (976326555065744970409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (976326555065744970409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P03AtanP0 * (q11EdgeS003G023082P03AtanDown ^ 2)) = q11EdgeS003G023082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03AtanDown ^ 2) 0 q11EdgeS003G023082P03AtanP0 q11EdgeS003G023082P03AtanP1 q11EdgeS003G023082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0416d1a6c9811296 : q11EdgeS003G023082P03AtanP2 = N3.frac (953213542126545145940314223124080285627281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanP2_exact : (q11EdgeS003G023082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P03AtanP2 = N3.frac (953213542126545145940314223124080285627281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0416d1a6c9811296
  have hBridge2 : q11EdgeS003G023082P03AtanP1 = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5f4be62e48a200c
  have hBridge3 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge10 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (976326555065744970409 : Int) * (976326555065744970409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (953213542126545145940314223124080285627281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P03AtanP1 * (q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (953213542126545145940314223124080285627281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (953213542126545145940314223124080285627281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (953213542126545145940314223124080285627281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P03AtanP1 * (q11EdgeS003G023082P03AtanDown ^ 2)) = q11EdgeS003G023082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03AtanDown ^ 2) 1 q11EdgeS003G023082P03AtanP1 q11EdgeS003G023082P03AtanP2 q11EdgeS003G023082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ecdfb0d3c1e3083 : q11EdgeS003G023082P03AtanP3 = N3.frac (930647693826426192508447006633483187889353754660860857348127929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanP3_exact : (q11EdgeS003G023082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P03AtanP3 = N3.frac (930647693826426192508447006633483187889353754660860857348127929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1ecdfb0d3c1e3083
  have hBridge2 : q11EdgeS003G023082P03AtanP2 = N3.frac (953213542126545145940314223124080285627281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0416d1a6c9811296
  have hBridge3 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge10 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (953213542126545145940314223124080285627281 : Int) * (976326555065744970409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (930647693826426192508447006633483187889353754660860857348127929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P03AtanP2 * (q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (930647693826426192508447006633483187889353754660860857348127929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (930647693826426192508447006633483187889353754660860857348127929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (930647693826426192508447006633483187889353754660860857348127929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P03AtanP2 * (q11EdgeS003G023082P03AtanDown ^ 2)) = q11EdgeS003G023082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03AtanDown ^ 2) 2 q11EdgeS003G023082P03AtanP2 q11EdgeS003G023082P03AtanP3 q11EdgeS003G023082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b79b026b9aceb50f : q11EdgeS003G023082P03AtanP4 = N3.frac (908616056893434857585361356395221174416093451360738023955355519516673635903651452961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanP4_exact : (q11EdgeS003G023082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P03AtanP4 = N3.frac (908616056893434857585361356395221174416093451360738023955355519516673635903651452961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b79b026b9aceb50f
  have hBridge2 : q11EdgeS003G023082P03AtanP3 = N3.frac (930647693826426192508447006633483187889353754660860857348127929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1ecdfb0d3c1e3083
  have hBridge3 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge10 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (930647693826426192508447006633483187889353754660860857348127929 : Int) * (976326555065744970409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (908616056893434857585361356395221174416093451360738023955355519516673635903651452961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P03AtanP3 * (q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (908616056893434857585361356395221174416093451360738023955355519516673635903651452961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (908616056893434857585361356395221174416093451360738023955355519516673635903651452961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (908616056893434857585361356395221174416093451360738023955355519516673635903651452961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P03AtanP3 * (q11EdgeS003G023082P03AtanDown ^ 2)) = q11EdgeS003G023082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03AtanDown ^ 2) 3 q11EdgeS003G023082P03AtanP3 q11EdgeS003G023082P03AtanP4 q11EdgeS003G023082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c0bddeaccc7b6fa : q11EdgeS003G023082P03AtanP5 = N3.frac (887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanP5_exact : (q11EdgeS003G023082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P03AtanP5 = N3.frac (887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c0bddeaccc7b6fa
  have hBridge2 : q11EdgeS003G023082P03AtanP4 = N3.frac (908616056893434857585361356395221174416093451360738023955355519516673635903651452961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b79b026b9aceb50f
  have hBridge3 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge10 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (908616056893434857585361356395221174416093451360738023955355519516673635903651452961 : Int) * (976326555065744970409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P03AtanP4 * (q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P03AtanP4 * (q11EdgeS003G023082P03AtanDown ^ 2)) = q11EdgeS003G023082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03AtanDown ^ 2) 4 q11EdgeS003G023082P03AtanP4 q11EdgeS003G023082P03AtanP5 q11EdgeS003G023082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b56172fdf27ead5c : q11EdgeS003G023082P03AtanP6 = N3.frac (866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanP6_exact : (q11EdgeS003G023082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P03AtanP6 = N3.frac (866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b56172fdf27ead5c
  have hBridge2 : q11EdgeS003G023082P03AtanP5 = N3.frac (887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c0bddeaccc7b6fa
  have hBridge3 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31246224653 : Int) * (-31246224653 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976326555065744970409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P03AtanDown ^ 2) = (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanDown) := pow_two q11EdgeS003G023082P03AtanDown
  have hBridge10 : (q11EdgeS003G023082P03AtanDown ^ 2) = N3.frac (976326555065744970409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (887105984704188192396832606697792219248494574946085708998930130339295217768834865164753684104970800431049 : Int) * (976326555065744970409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P03AtanP5 * (q11EdgeS003G023082P03AtanDown ^ 2)) = N3.frac (866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P03AtanP5 * (q11EdgeS003G023082P03AtanDown ^ 2)) = q11EdgeS003G023082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P03AtanDown ^ 2) 5 q11EdgeS003G023082P03AtanP5 q11EdgeS003G023082P03AtanP6 q11EdgeS003G023082P03AtanP5_exact hBridge19
def q11EdgeS003G023082P03AtanSeries : QI := ⟨((-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891 : Rat) / (6435 * 2 ^ 507)), ((-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G023082P03AtanShifted : QI := ⟨((48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221 : Rat) / (613689422607421875 * 2 ^ 507)), ((48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G023082P03AtanPositive : QI := ⟨((355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133 : Rat) / (613689422607421875 * 2 ^ 507)), ((355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G023082P03AtanValue : QI := ⟨((1520177225209 : Rat) / 1099511627776), ((1520177225211 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5a9fe75b11056cc8 : q11EdgeS003G023082P03AtanSeries.lo = N3.frac (-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6dc1ff6283b6aaea : q11EdgeS003G023082P03AtanSeries.hi = N3.frac (-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanSeries_exact : atser q11EdgeS003G023082P03AtanRatio = q11EdgeS003G023082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P03AtanRatio q11EdgeS003G023082P03AtanDown q11EdgeS003G023082P03AtanUp q11EdgeS003G023082P03AtanH0 q11EdgeS003G023082P03AtanP6 q11EdgeS003G023082P03AtanSeries
    q11EdgeS003G023082P03AtanDown_exact q11EdgeS003G023082P03AtanUp_exact q11EdgeS003G023082P03AtanH0_exact q11EdgeS003G023082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P03AtanDown = N3.frac (-31246224653) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082P03AtanUp = N3.frac (-62492449305) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P03AtanH0 = N3.frac (1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f422da8e312c222d
  have hBridge7 : q11EdgeS003G023082P03AtanP6 = N3.frac (866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b56172fdf27ead5c
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31246224653 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31246224652 rfl
  have hBridge11 : q11EdgeS003G023082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-31246224653 : Int) * (1246914036608837202058765316932268952648926547845336239929047890580815459082553244969765628966359848595061329636721854891 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-38961356110858793500632135200670420479485378353271129251145339169483922486428787965159439035440724008840352732141897956399052827823 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanH0) = N3.frac (-38961356110858793500632135200670420479485378353271129251145339169483922486428787965159439035440724008840352732141897956399052827823) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G023082P03AtanDown) = N3.frac (31246224653) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31246224653) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31246224653 : Int) * (866105130024445508668500431136422362037360081953423887049285390548377527524036807492320731038428635831693624130343360949829041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (27062515465859599745612823375916009214912251899771173857278468596185447089672744944345967134355931131305424477044450410265425677029547773 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G023082P03AtanDown) * q11EdgeS003G023082P03AtanP6) = N3.frac (27062515465859599745612823375916009214912251899771173857278468596185447089672744944345967134355931131305424477044450410265425677029547773) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27062515465859599745612823375916009214912251899771173857278468596185447089672744944345967134355931131305424477044450410265425677029547773 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (27062515465859599745612823375916009214912251899771173857278468596185447089672744944345967134355931131305424477044450410265425677029547773 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G023082P03AtanDown) * q11EdgeS003G023082P03AtanP6) / (13 : Rat)) = N3.frac (27062515465859599745612823375916009214912251899771173857278468596185447089672744944345967134355931131305424477044450410265425677029547773) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-38961356110858793500632135200670420479485378353271129251145339169483922486428787965159439035440724008840352732141897956399052827823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (27062515465859599745612823375916009214912251899771173857278468596185447089672744944345967134355931131305424477044450410265425677029547773 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanH0) - (((-q11EdgeS003G023082P03AtanDown) * q11EdgeS003G023082P03AtanP6) / (13 : Rat))) = N3.frac (-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-38961356110858793500632135200670420479485378353271129251145339169483922486428787965159439035440724008840352732141897956399052827823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (27062515465859599745612823375916009214912251899771173857278468596185447089672744944345967134355931131305424477044450410265425677029547773 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-153079515451256562207405826563196813120047234877672350118497589074102062592359292266821774550394804597259543228785503839764429861569995322151674643687740621 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanH0) + (((-q11EdgeS003G023082P03AtanDown) * q11EdgeS003G023082P03AtanP6) / (13 : Rat))) = N3.frac (-153079515451256562207405826563196813120047234877672350118497589074102062592359292266821774550394804597259543228785503839764429861569995322151674643687740621) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-62492449305 : Int) * 549755813888 - (-31246224653 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G023082P03AtanUp - q11EdgeS003G023082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-153079515451256562207405826563196813120047234877672350118497589074102062592359292266821774550394804597259543228785503839764429861569995322151674643687740621 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanH0) + (((-q11EdgeS003G023082P03AtanDown) * q11EdgeS003G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P03AtanUp - q11EdgeS003G023082P03AtanDown)) = N3.frac (-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G023082P03AtanSeries.lo = N3.frac (-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a9fe75b11056cc8
  have hBridge53 : q11EdgeS003G023082P03AtanSeries.hi = N3.frac (-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6dc1ff6283b6aaea
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanH0) - (((-q11EdgeS003G023082P03AtanDown) * q11EdgeS003G023082P03AtanP6) / (13 : Rat))) = q11EdgeS003G023082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G023082P03AtanDown * q11EdgeS003G023082P03AtanH0) + (((-q11EdgeS003G023082P03AtanDown) * q11EdgeS003G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P03AtanUp - q11EdgeS003G023082P03AtanDown)) = q11EdgeS003G023082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a56fb267fb8ceb34 : q11EdgeS003G023082P03AtanShifted.lo = N3.frac (48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_397ca77e3bd28b44 : q11EdgeS003G023082P03AtanShifted.hi = N3.frac (48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanShifted_exact : atanS q11EdgeS003G023082P03AtanReduced = q11EdgeS003G023082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P03AtanReduced q11EdgeS003G023082P03AtanRatio q11EdgeS003G023082P03AtanIndex q11EdgeS003G023082P03AtanSeries q11EdgeS003G023082P03AtanShifted
    q11EdgeS003G023082P03AtanIndex_exact q11EdgeS003G023082P03AtanRatio_exact q11EdgeS003G023082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P03AtanSeries.lo = N3.frac (-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a9fe75b11056cc8
  have hBridge9 : q11EdgeS003G023082P03AtanSeries.hi = N3.frac (-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6dc1ff6283b6aaea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-153079515451256588999296137764200561276742377034521472881626969847564181298043202490414393326412299499767006241157323832134662135575901484923094902940035891 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P03AtanSeries.lo) = N3.frac (48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-153079515448804358603733535302339808948450674187060505752280659221101736049977789930480808758710945982365308507787763812693354224566551996529577461565428941 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P03AtanSeries.hi) = N3.frac (48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P03AtanShifted.lo = N3.frac (48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a56fb267fb8ceb34
  have hBridge21 : q11EdgeS003G023082P03AtanShifted.hi = N3.frac (48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_397ca77e3bd28b44
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P03AtanSeries.lo) = q11EdgeS003G023082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P03AtanSeries.hi) = q11EdgeS003G023082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2d906931af48ce37 : q11EdgeS003G023082P03AtanPositive.lo = N3.frac (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_060f2f10d9be3202 : q11EdgeS003G023082P03AtanPositive.hi = N3.frac (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P03AtanPositive_exact : atanP q11EdgeS003G023082P03AtanMagnitude = q11EdgeS003G023082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P03AtanMagnitude q11EdgeS003G023082P03AtanReduced q11EdgeS003G023082P03AtanShifted q11EdgeS003G023082P03AtanPositive
    q11EdgeS003G023082P03AtanReduced_exact q11EdgeS003G023082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P03AtanMagnitude = N3.frac (2205876747174426760311) (420125143262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (420125143262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420125143262499999999 rfl
  have hInt7 : (1 : Int) * 420125143262500000000 < (2205876747174426760311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785751603911926760310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P03AtanShifted.lo = N3.frac (48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a56fb267fb8ceb34
  have hBridge24 : q11EdgeS003G023082P03AtanShifted.hi = N3.frac (48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_397ca77e3bd28b44
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (48393098603199133982509897361773465723047911410947251749884229009336864755003444533235930429433158845196399267149710810365966982832875052702183042069060971573782051661507 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P03AtanShifted.hi) = N3.frac (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (48393098602965271067379753698969382795413039830210435260784543524695603801131850349497180778616569662139167216000002873910679755300132853093259932907871252268712005884221 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P03AtanShifted.lo) = N3.frac (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P03AtanPositive.lo = N3.frac (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d906931af48ce37
  have hBridge46 : q11EdgeS003G023082P03AtanPositive.hi = N3.frac (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_060f2f10d9be3202
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P03AtanShifted.hi) = q11EdgeS003G023082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P03AtanShifted.lo) = q11EdgeS003G023082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P03AtanValue_exact : atanI q11EdgeS003G023082P03AtanArgument = q11EdgeS003G023082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P03AtanArgument q11EdgeS003G023082P03AtanMagnitude q11EdgeS003G023082P03AtanPositive q11EdgeS003G023082P03AtanValue
    q11EdgeS003G023082P03AtanMagnitude_exact q11EdgeS003G023082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P03AtanArgument = N3.frac (2205876747174426760311) (420125143262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (420125143262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420125143262499999999 rfl
  have hInt7 : (0 : Int) * 420125143262500000000 ≤ (2205876747174426760311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2205876747174426760311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P03AtanPositive.lo = N3.frac (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d906931af48ce37
  have hBridge10 : q11EdgeS003G023082P03AtanPositive.hi = N3.frac (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_060f2f10d9be3202
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1520177225209 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249980097535669260779529270226400698318263060612593782221155472649539517934332287249427903237948133952537979994968295327164910489715361168214919001957107423147272551006208 rfl
  have hInt13 : (355509192455333527324217373631973019644722610595399123771317332211935058274166157388649636459864541899200169266574010841598130663995600383387098695839263249678396375587133 : Int) * 1099511627776 < ((1520177225209 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7152087056758387334910130397202823953637471202434561532811567800883101448774167348641469859185572727954644667639725387487348371036256315893590214810892576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P03AtanPositive.lo) = N3.frac (1520177225209) 1099511627776 := root129_rdn_cert (1520177225209 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1520177225211 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249982908848025544413633106454579454109862323479880103420250160906171784317399543072903444681423161205626742772223962040393850144941661821250707316948448891136250147241983 rfl
  have hInt17 : (355509192455567390240633178217739240812929679179253957871776520355651460946807586774640499207596663355247748183209387311455881014841382686569283099304211056404008967448259 : Int) * 1099511627776 ≤ (1520177225211 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7149275744402103700806294169024068162038208335148240333716879544250835065706911525165928415710545474865881890384058674258408715809955662857801899819551108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G023082P03AtanPositive.hi) = N3.frac (1520177225211) 1099511627776 := root129_rup_cert (1520177225211 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P03AtanValue.lo = N3.frac (1520177225209) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G023082P03AtanValue.hi = N3.frac (1520177225211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1520177225209 : Int) * 1099511627776 = (1520177225209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P03AtanPositive.lo) = q11EdgeS003G023082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1520177225211 : Int) * 1099511627776 = (1520177225211 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P03AtanPositive.hi) = q11EdgeS003G023082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P03 : EV := ⟨⟨((-163528576233 : Rat) / 549755813888), ((-327057152453 : Rat) / 1099511627776)⟩, ⟨((1241315578399 : Rat) / 2199023255552), ((1241315578413 : Rat) / 2199023255552)⟩, ⟨((1520177225209 : Rat) / 1099511627776), ((1520177225211 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G023082P03AtU_exact : edge q11EdgeS003G023082P03U q11EdgeS003G023082Y = q11EdgeS003G023082P03 := by
  refine q11Edge082_exact q11EdgeS003G023082P03U q11EdgeS003G023082Y q11EdgeS003G023082P03LogArgument q11EdgeS003G023082P03AtanArgument q11EdgeS003G023082P03LogValue q11EdgeS003G023082P03AtanValue q11EdgeS003G023082P03
    q11EdgeS003G023082P03LogArgument_exact q11EdgeS003G023082P03AtanArgument_exact q11EdgeS003G023082P03LogValue_exact q11EdgeS003G023082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P03U = N3.frac (2205876747174426760311) (1276926280734743601250) := rfl
  have hBridge5 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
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
  have hInt17 : 0 < (1276926280734743601250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276926280734743601249 rfl
  have hInt18 : (0 : Int) * 1276926280734743601250 ≤ (2205876747174426760311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2205876747174426760311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P03LogValue.lo = N3.frac (1241315578399) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G023082P03LogValue.hi = N3.frac (1241315578413) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1241315578399 : Int) * (2199023255552 : Int) = (1241315578399 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.lo) = N3.frac (1241315578399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1241315578413 : Int) * (2199023255552 : Int) = (1241315578413 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.hi) = N3.frac (1241315578413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P03AtanValue.lo = N3.frac (1520177225209) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G023082P03AtanValue.hi = N3.frac (1520177225211) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1241315578399 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-957707677153 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.lo) - (1 : Rat)) = N3.frac (-957707677153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1276926280734743601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2205876747174426760311 : Int) * (-957707677153 : Int) * (2807990586961222972576775536640000 : Int) = (-2112585095622235708741770901874583 : Int) * 1276926280734743601250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2112585095622235708741770901874583) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (1520177225209 : Int) * (8774970584253821789302423552 : Int) = (3991654215783255321902265625 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P03AtanValue.lo) = N3.frac (3991654215783255321902265625) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (75891637485438458718291230720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2112585095622235708741770901874583 : Int) * 8774970584253821789302423552 + (3991654215783255321902265625 : Int) * 2807990586961222972576775536640000) * (75891637485438458718291230720000 : Int) = (-22574479637070108263055294645259 : Int) * 2807990586961222972576775536640000 * 8774970584253821789302423552 := rfl
  have hBridge57 : ((q11EdgeS003G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P03AtanValue.lo)) = N3.frac (-22574479637070108263055294645259) (75891637485438458718291230720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1241315578413 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-957707677139 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.hi) - (1 : Rat)) = N3.frac (-957707677139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1276926280734743601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2205876747174426760311 : Int) * (-957707677139 : Int) * (2807990586961222972576775536640000 : Int) = (-2112585095591353434281328927230229 : Int) * 1276926280734743601250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2112585095591353434281328927230229) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (1520177225211 : Int) * (8774970584253821789302423552 : Int) = (3991654215788506886193046875 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P03AtanValue.hi) = N3.frac (3991654215788506886193046875) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2112585095591353434281328927230229 : Int) * 8774970584253821789302423552 + (3991654215788506886193046875 : Int) * 2807990586961222972576775536640000) * (2807990586961222972576775536640000 : Int) = (-835255746539031230699553927230229 : Int) * 2807990586961222972576775536640000 * 8774970584253821789302423552 := rfl
  have hBridge77 : ((q11EdgeS003G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P03AtanValue.hi)) = N3.frac (-835255746539031230699553927230229) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (75891637485438458718291230720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-327057152466 : Int) * 75891637485438458718291230720000 ≤ (-22574479637070108263055294645259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18326400143746970077803384406016 rfl
  have hInt80 : (-22574479637070108263055294645259 : Int) * 1099511627776 < ((-327057152466 : Int)+1) * 75891637485438458718291230720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57565237341691488640487846313983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P03AtanValue.lo))) = N3.frac (-327057152466) 1099511627776 := root129_rdn_cert (-327057152466 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2807990586961222972576775536640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-327057152453 : Int)-1) * 2807990586961222972576775536640000 < (-835255746539031230699553927230229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2785339543762416180603604011319295 rfl
  have hInt84 : (-835255746539031230699553927230229 : Int) * 1099511627776 ≤ (-327057152453 : Int) * 2807990586961222972576775536640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22651043198806791973171525320704 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P03AtanValue.hi))) = N3.frac (-327057152453) 1099511627776 := root129_rup_cert (-327057152453 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P03.g.lo = N3.frac (-163528576233) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-327057152466 : Int) * 549755813888 = (-163528576233 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P03AtanValue.lo))) = q11EdgeS003G023082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P03.g.hi = N3.frac (-327057152453) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-327057152453 : Int) * 1099511627776 = (-327057152453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P03AtanValue.hi))) = q11EdgeS003G023082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P03.l.lo = N3.frac (1241315578399) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1241315578399 : Int) * 2199023255552 = (1241315578399 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.lo) = q11EdgeS003G023082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P03.l.hi = N3.frac (1241315578413) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1241315578413 : Int) * 2199023255552 = (1241315578413 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P03LogValue.hi) = q11EdgeS003G023082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P03.a.lo = N3.frac (1520177225209) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1520177225209 : Int) * 1099511627776 = (1520177225209 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G023082P03AtanValue.lo = q11EdgeS003G023082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P03.a.hi = N3.frac (1520177225211) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1520177225211 : Int) * 1099511627776 = (1520177225211 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G023082P03AtanValue.hi = q11EdgeS003G023082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P03_exact : edge (q11EdgeS003G023082X - pinnedEdge 3) q11EdgeS003G023082Y = q11EdgeS003G023082P03 := by
  rw [q11EdgeS003G023082P03U_exact]
  exact q11EdgeS003G023082P03AtU_exact

end Li2Lean.P0.Q11Data
end
