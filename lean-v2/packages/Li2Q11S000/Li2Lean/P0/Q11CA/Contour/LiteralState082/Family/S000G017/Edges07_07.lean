/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082P07U : Rat := ((200182849008721916483 : Rat) / 156278153224026100625)
def q11EdgeS000G017082P07LogArgument : Rat := ((40096241525079268788121712586136427089289 : Rat) / 24422861175112179509121985011242625390625)
def q11EdgeS000G017082P07AtanArgument : Rat := ((4655415093226091081 : Rat) / 111696896875000000)
theorem q11EdgeS000G017082P07U_exact : q11EdgeS000G017082X - pinnedEdge 7 = q11EdgeS000G017082P07U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156278153224026100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (36 : Int) * 1250225225792208805000) * (156278153224026100625 : Int) = (200182849008721916483 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 7) = N3.frac (200182849008721916483) (156278153224026100625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P07U = N3.frac (200182849008721916483) (156278153224026100625) := rfl
  have hInt9 : (156278153224026100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156278153224026100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200182849008721916483 : Int) * 156278153224026100625 = (200182849008721916483 : Int) * 156278153224026100625 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 7) = q11EdgeS000G017082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P07LogArgument_exact : q11EdgeS000G017082P07U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P07LogArgument := by
  have hBridge1 : q11EdgeS000G017082P07U = N3.frac (200182849008721916483) (156278153224026100625) := rfl
  have hInt2 : (156278153224026100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156278153224026100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200182849008721916483 : Int) * (200182849008721916483 : Int) * (24422861175112179509121985011242625390625 : Int) = (40073173037248757180690071961136427089289 : Int) * 156278153224026100625 * 156278153224026100625 := rfl
  have hBridge6 : (q11EdgeS000G017082P07U * q11EdgeS000G017082P07U) = N3.frac (40073173037248757180690071961136427089289) (24422861175112179509121985011242625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07U ^ 2) = (q11EdgeS000G017082P07U * q11EdgeS000G017082P07U) := pow_two q11EdgeS000G017082P07U
  have hBridge8 : (q11EdgeS000G017082P07U ^ 2) = N3.frac (40073173037248757180690071961136427089289) (24422861175112179509121985011242625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40073173037248757180690071961136427089289 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 24422861175112179509121985011242625390625) * (24422861175112179509121985011242625390625 : Int) = (40096241525079268788121712586136427089289 : Int) * 24422861175112179509121985011242625390625 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P07U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (40096241525079268788121712586136427089289) (24422861175112179509121985011242625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P07LogArgument = N3.frac (40096241525079268788121712586136427089289) (24422861175112179509121985011242625390625) := rfl
  have hInt23 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40096241525079268788121712586136427089289 : Int) * 24422861175112179509121985011242625390625 = (40096241525079268788121712586136427089289 : Int) * 24422861175112179509121985011242625390625 := rfl
  have hBridge26 : ((q11EdgeS000G017082P07U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P07AtanArgument_exact : q11EdgeS000G017082P07U / q11EdgeS000G017082Y = q11EdgeS000G017082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P07U = N3.frac (200182849008721916483) (156278153224026100625) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (156278153224026100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (111696896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200182849008721916483 : Int) * 250045045158441761 * (111696896875000000 : Int) = (4655415093226091081 : Int) * 156278153224026100625 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P07U / q11EdgeS000G017082Y) = N3.frac (4655415093226091081) (111696896875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P07AtanArgument = N3.frac (4655415093226091081) (111696896875000000) := rfl
  have hInt10 : (111696896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (111696896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4655415093226091081 : Int) * 111696896875000000 = (4655415093226091081 : Int) * 111696896875000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P07U / q11EdgeS000G017082Y) = q11EdgeS000G017082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P07LogK : Int := 1
def q11EdgeS000G017082P07LogDown : Rat := ((902561814335 : Rat) / 1099511627776)
def q11EdgeS000G017082P07LogUp : Rat := ((14102528349 : Rat) / 17179869184)
def q11EdgeS000G017082P07LogY : Rat := ((-196949813441 : Rat) / 2002073442111)
theorem q11EdgeS000G017082P07LogK_exact : logRed q11EdgeS000G017082P07LogArgument = q11EdgeS000G017082P07LogK := by
  have hBridge1 : q11EdgeS000G017082P07LogArgument = N3.frac (40096241525079268788121712586136427089289) (24422861175112179509121985011242625390625) := rfl
  have hInt2 : (24422861175112179509121985011242625390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4322185779161011129913454773856426358016 : Int) * 40096241525079268788121712586136427089289 + (7095950129467450013243433336081687161057 : Int) * 24422861175112179509121985011242625390625 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P07LogArgument.num = (40096241525079268788121712586136427089289 : Int) ∧ q11EdgeS000G017082P07LogArgument.den = (24422861175112179509121985011242625390625 : Nat) := N3.canonical hInt2 (-4322185779161011129913454773856426358016) (7095950129467450013243433336081687161057) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40096241525079268788121712586136427089289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40096241525079268788121712586136427089289 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40096241525079268788121712586136427089289 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24422861175112179509121985011242625390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24422861175112179509121985011242625390625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24422861175112179509121985011242625390625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40096241525079268788121712586136427089289 : Int) * 1 * (24422861175112179509121985011242625390625 : Int) = (40096241525079268788121712586136427089289 : Int) * 24422861175112179509121985011242625390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P07LogArgument / pow2z (0 : Int)) = N3.frac (40096241525079268788121712586136427089289) (24422861175112179509121985011242625390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24422861175112179509121985011242625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24422861175112179509121985011242625390624 rfl
  have hInt41 : (4 : Int) * 24422861175112179509121985011242625390625 < (40096241525079268788121712586136427089289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22597279874789088327877197713438779705366 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G017082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40096241525079268788121712586136427089289 : Int) - (Nat.log2 24422861175112179509121985011242625390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G017082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G017082P07LogDown_exact : rdn (q11EdgeS000G017082P07LogArgument / pow2z q11EdgeS000G017082P07LogK) = q11EdgeS000G017082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogArgument = N3.frac (40096241525079268788121712586136427089289) (24422861175112179509121985011242625390625) := rfl
  have hInt10 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48845722350224359018243970022485250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40096241525079268788121712586136427089289 : Int) * 1 * (48845722350224359018243970022485250781250 : Int) = (40096241525079268788121712586136427089289 : Int) * 24422861175112179509121985011242625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P07LogArgument / pow2z q11EdgeS000G017082P07LogK) = N3.frac (40096241525079268788121712586136427089289) (48845722350224359018243970022485250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48845722350224359018243970022485250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902561814335 : Int) * 48845722350224359018243970022485250781250 ≤ (40096241525079268788121712586136427089289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17393782840838110024050868850413885272514 rfl
  have hInt18 : (40096241525079268788121712586136427089289 : Int) * 1099511627776 < ((902561814335 : Int)+1) * 48845722350224359018243970022485250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31451939509386248994193101172071365508735 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P07LogArgument / pow2z q11EdgeS000G017082P07LogK)) = N3.frac (902561814335) 1099511627776 := root129_rdn_cert (902561814335 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P07LogDown = N3.frac (902561814335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902561814335 : Int) * 1099511627776 = (902561814335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P07LogArgument / pow2z q11EdgeS000G017082P07LogK)) = q11EdgeS000G017082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P07LogUp_exact : rup (q11EdgeS000G017082P07LogArgument / pow2z q11EdgeS000G017082P07LogK) = q11EdgeS000G017082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogArgument = N3.frac (40096241525079268788121712586136427089289) (24422861175112179509121985011242625390625) := rfl
  have hInt10 : (24422861175112179509121985011242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48845722350224359018243970022485250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40096241525079268788121712586136427089289 : Int) * 1 * (48845722350224359018243970022485250781250 : Int) = (40096241525079268788121712586136427089289 : Int) * 24422861175112179509121985011242625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P07LogArgument / pow2z q11EdgeS000G017082P07LogK) = N3.frac (40096241525079268788121712586136427089289) (48845722350224359018243970022485250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48845722350224359018243970022485250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902561814336 : Int)-1) * 48845722350224359018243970022485250781250 < (40096241525079268788121712586136427089289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17393782840838110024050868850413885272513 rfl
  have hInt18 : (40096241525079268788121712586136427089289 : Int) * 1099511627776 ≤ (902561814336 : Int) * 48845722350224359018243970022485250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31451939509386248994193101172071365508736 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P07LogArgument / pow2z q11EdgeS000G017082P07LogK)) = N3.frac (902561814336) 1099511627776 := root129_rup_cert (902561814336 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P07LogUp = N3.frac (14102528349) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902561814336 : Int) * 17179869184 = (14102528349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P07LogArgument / pow2z q11EdgeS000G017082P07LogK)) = q11EdgeS000G017082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P07LogY_exact : logCoordinate q11EdgeS000G017082P07LogDown = q11EdgeS000G017082P07LogY := by
  have hBridge1 : q11EdgeS000G017082P07LogDown = N3.frac (902561814335) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902561814335 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-196949813441 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P07LogDown - (1 : Rat)) = N3.frac (-196949813441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902561814335 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2002073442111 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P07LogDown + (1 : Rat)) = N3.frac (2002073442111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-196949813441 : Int) * 1099511627776 * (2002073442111 : Int) = (-196949813441 : Int) * 1099511627776 * (2002073442111 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P07LogDown - (1 : Rat)) / (q11EdgeS000G017082P07LogDown + (1 : Rat))) = N3.frac (-196949813441) (2002073442111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P07LogDown = ((q11EdgeS000G017082P07LogDown - (1 : Rat)) / (q11EdgeS000G017082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P07LogDown = N3.frac (-196949813441) (2002073442111) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt23 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-196949813441 : Int) * 2002073442111 = (-196949813441 : Int) * 2002073442111 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P07LogDown = q11EdgeS000G017082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P07LogH0 : Rat := ((399638765548219017450104178820938586778495309499947180082850843323703192710032630350879723112866246733071904932963393451191052 : Rat) / 398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385)
def q11EdgeS000G017082P07LogH1 : Rat := ((33320487097975041402193578586213983220971316658794475108709217548788063586972915630567893890970407307 : Rat) / 99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185)
def q11EdgeS000G017082P07LogH2 : Rat := ((4993269651601938876948616178942757441954242624302594261695636275074818937952 : Rat) / 24793666632964727785983281010590470776263624459524601207829012245361034601985)
def q11EdgeS000G017082P07LogH3 : Rat := ((178071727056664893130651764721119650103486930840631 : Rat) / 1237116911705713361879522843998934462049202834958157)
def q11EdgeS000G017082P07LogH4 : Rat := ((4937820200533118520871540 : Rat) / 44091278743668064349499531)
def q11EdgeS000G017082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P07LogP1 : Rat := ((38789229014444704260481 : Rat) / 4008298067606187668136321)
def q11EdgeS000G017082P07LogP2 : Rat := ((1504604287535038883002795799470757953098351361 : Rat) / 16066453398775498206227569402583564442197439415041)
def q11EdgeS000G017082P07LogP3 : Rat := ((58362440285312032719195009620789788825552918394384739678653804864641 : Rat) / 64399134111596695548008522105429794224061362232531431708646785052885804161)
def q11EdgeS000G017082P07LogP4 : Rat := ((2263834062068821963441662592063468906594109250058666507112581411678814457767921056210552321 : Rat) / 258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681)
def q11EdgeS000G017082P07LogP5 : Rat := ((87812377884288162421555799636645929221735784963783879098319641053239452057665655312160375321925143596138863126401 : Rat) / 1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601)
def q11EdgeS000G017082P07LogP6 : Rat := ((3406174436056612863107067208944537321463635386021061662469501928710309021509004856622492316471094899229474011243729084652224236332058881 : Rat) / 4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921)
theorem q11EdgeS000G017082P07LogH6_exact : hsum (q11EdgeS000G017082P07LogY ^ 2) 6 0 = q11EdgeS000G017082P07LogH6 := by
  have hBridge1 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt2 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge6 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge8 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P07LogH5_exact : hsum (q11EdgeS000G017082P07LogY ^ 2) 5 1 = q11EdgeS000G017082P07LogH5 := by
  have hBridge1 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt2 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge6 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge8 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38789229014444704260481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4008298067606187668136321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH6)) = q11EdgeS000G017082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 5 0 q11EdgeS000G017082P07LogH6 q11EdgeS000G017082P07LogH5 q11EdgeS000G017082P07LogH6_exact hBridge32
theorem q11EdgeS000G017082P07LogH4_exact : hsum (q11EdgeS000G017082P07LogY ^ 2) 4 2 = q11EdgeS000G017082P07LogH4 := by
  have hBridge1 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt2 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge6 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge8 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogH4 = N3.frac (4937820200533118520871540) (44091278743668064349499531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44091278743668064349499531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38789229014444704260481 : Int) * (1 : Int) * (44091278743668064349499531 : Int) = (38789229014444704260481 : Int) * 4008298067606187668136321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH5) = N3.frac (38789229014444704260481) (44091278743668064349499531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44091278743668064349499531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44091278743668064349499531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44091278743668064349499531 + (38789229014444704260481 : Int) * 9) * (44091278743668064349499531 : Int) = (4937820200533118520871540 : Int) * 9 * 44091278743668064349499531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH5)) = N3.frac (4937820200533118520871540) (44091278743668064349499531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44091278743668064349499531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44091278743668064349499531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4937820200533118520871540 : Int) * 44091278743668064349499531 = (4937820200533118520871540 : Int) * 44091278743668064349499531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH5)) = q11EdgeS000G017082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 4 1 q11EdgeS000G017082P07LogH5 q11EdgeS000G017082P07LogH4 q11EdgeS000G017082P07LogH5_exact hBridge32
theorem q11EdgeS000G017082P07LogH3_exact : hsum (q11EdgeS000G017082P07LogY ^ 2) 3 3 = q11EdgeS000G017082P07LogH3 := by
  have hBridge1 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt2 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge6 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge8 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogH3 = N3.frac (178071727056664893130651764721119650103486930840631) (1237116911705713361879522843998934462049202834958157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P07LogH4 = N3.frac (4937820200533118520871540) (44091278743668064349499531) := rfl
  have hInt19 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44091278743668064349499531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176730987386530480268503263428419208864171833565451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38789229014444704260481 : Int) * (4937820200533118520871540 : Int) * (176730987386530480268503263428419208864171833565451 : Int) = (191534238590630408878357327528634462759299610740 : Int) * 4008298067606187668136321 * 44091278743668064349499531 := rfl
  have hBridge23 : ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH4) = N3.frac (191534238590630408878357327528634462759299610740) (176730987386530480268503263428419208864171833565451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176730987386530480268503263428419208864171833565451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1237116911705713361879522843998934462049202834958157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176730987386530480268503263428419208864171833565451 + (191534238590630408878357327528634462759299610740 : Int) * 7) * (1237116911705713361879522843998934462049202834958157 : Int) = (178071727056664893130651764721119650103486930840631 : Int) * 7 * 176730987386530480268503263428419208864171833565451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH4)) = N3.frac (178071727056664893130651764721119650103486930840631) (1237116911705713361879522843998934462049202834958157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1237116911705713361879522843998934462049202834958157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1237116911705713361879522843998934462049202834958157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178071727056664893130651764721119650103486930840631 : Int) * 1237116911705713361879522843998934462049202834958157 = (178071727056664893130651764721119650103486930840631 : Int) * 1237116911705713361879522843998934462049202834958157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH4)) = q11EdgeS000G017082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 3 2 q11EdgeS000G017082P07LogH4 q11EdgeS000G017082P07LogH3 q11EdgeS000G017082P07LogH4_exact hBridge32
theorem q11EdgeS000G017082P07LogH2_exact : hsum (q11EdgeS000G017082P07LogY ^ 2) 2 4 = q11EdgeS000G017082P07LogH2 := by
  have hBridge1 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt2 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge6 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge8 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogH2 = N3.frac (4993269651601938876948616178942757441954242624302594261695636275074818937952) (24793666632964727785983281010590470776263624459524601207829012245361034601985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P07LogH3 = N3.frac (178071727056664893130651764721119650103486930840631) (1237116911705713361879522843998934462049202834958157) := rfl
  have hInt19 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1237116911705713361879522843998934462049202834958157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958733326592945557196656202118094155252724891904920241565802449072206920397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38789229014444704260481 : Int) * (178071727056664893130651764721119650103486930840631 : Int) * (4958733326592945557196656202118094155252724891904920241565802449072206920397 : Int) = (6907265001798663950391995364932657340303546479534804025966765200522403511 : Int) * 4008298067606187668136321 * 1237116911705713361879522843998934462049202834958157 := rfl
  have hBridge23 : ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH3) = N3.frac (6907265001798663950391995364932657340303546479534804025966765200522403511) (4958733326592945557196656202118094155252724891904920241565802449072206920397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958733326592945557196656202118094155252724891904920241565802449072206920397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24793666632964727785983281010590470776263624459524601207829012245361034601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4958733326592945557196656202118094155252724891904920241565802449072206920397 + (6907265001798663950391995364932657340303546479534804025966765200522403511 : Int) * 5) * (24793666632964727785983281010590470776263624459524601207829012245361034601985 : Int) = (4993269651601938876948616178942757441954242624302594261695636275074818937952 : Int) * 5 * 4958733326592945557196656202118094155252724891904920241565802449072206920397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH3)) = N3.frac (4993269651601938876948616178942757441954242624302594261695636275074818937952) (24793666632964727785983281010590470776263624459524601207829012245361034601985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24793666632964727785983281010590470776263624459524601207829012245361034601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24793666632964727785983281010590470776263624459524601207829012245361034601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4993269651601938876948616178942757441954242624302594261695636275074818937952 : Int) * 24793666632964727785983281010590470776263624459524601207829012245361034601985 = (4993269651601938876948616178942757441954242624302594261695636275074818937952 : Int) * 24793666632964727785983281010590470776263624459524601207829012245361034601985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH3)) = q11EdgeS000G017082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 2 3 q11EdgeS000G017082P07LogH3 q11EdgeS000G017082P07LogH2 q11EdgeS000G017082P07LogH3_exact hBridge32
theorem q11EdgeS000G017082P07LogH1_exact : hsum (q11EdgeS000G017082P07LogY ^ 2) 1 5 = q11EdgeS000G017082P07LogH1 := by
  have hBridge1 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt2 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge6 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge8 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogH1 = N3.frac (33320487097975041402193578586213983220971316658794475108709217548788063586972915630567893890970407307) (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P07LogH2 = N3.frac (4993269651601938876948616178942757441954242624302594261695636275074818937952) (24793666632964727785983281010590470776263624459524601207829012245361034601985) := rfl
  have hInt19 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24793666632964727785983281010590470776263624459524601207829012245361034601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38789229014444704260481 : Int) * (4993269651601938876948616178942757441954242624302594261695636275074818937952 : Int) * (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 : Int) = (193685080046864127352187699220655420828308979775648911600915217337840203883616288988074917984674912 : Int) * 4008298067606187668136321 * 24793666632964727785983281010590470776263624459524601207829012245361034601985 := rfl
  have hBridge23 : ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH2) = N3.frac (193685080046864127352187699220655420828308979775648911600915217337840203883616288988074917984674912) (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 + (193685080046864127352187699220655420828308979775648911600915217337840203883616288988074917984674912 : Int) * 3) * (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 : Int) = (33320487097975041402193578586213983220971316658794475108709217548788063586972915630567893890970407307 : Int) * 3 * 99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH2)) = N3.frac (33320487097975041402193578586213983220971316658794475108709217548788063586972915630567893890970407307) (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33320487097975041402193578586213983220971316658794475108709217548788063586972915630567893890970407307 : Int) * 99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 = (33320487097975041402193578586213983220971316658794475108709217548788063586972915630567893890970407307 : Int) * 99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH2)) = q11EdgeS000G017082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 1 4 q11EdgeS000G017082P07LogH2 q11EdgeS000G017082P07LogH1 q11EdgeS000G017082P07LogH2_exact hBridge32
theorem q11EdgeS000G017082P07LogH0_exact : hsum (q11EdgeS000G017082P07LogY ^ 2) 0 6 = q11EdgeS000G017082P07LogH0 := by
  have hBridge1 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt2 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge6 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge8 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P07LogH0 = N3.frac (399638765548219017450104178820938586778495309499947180082850843323703192710032630350879723112866246733071904932963393451191052) (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P07LogH1 = N3.frac (33320487097975041402193578586213983220971316658794475108709217548788063586972915630567893890970407307) (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185) := rfl
  have hInt19 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38789229014444704260481 : Int) * (33320487097975041402193578586213983220971316658794475108709217548788063586972915630567893890970407307 : Int) * (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 : Int) = (1292476004916203899179590094320218391023799016312995583934906458290875011297188674764643049683370776778927677922914793734667 : Int) * 4008298067606187668136321 * 99380406053784531824524172660979983400429023037056478591324906994350670149267898024739456918957197185 := rfl
  have hBridge23 : ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH1) = N3.frac (1292476004916203899179590094320218391023799016312995583934906458290875011297188674764643049683370776778927677922914793734667) (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 + (1292476004916203899179590094320218391023799016312995583934906458290875011297188674764643049683370776778927677922914793734667 : Int) * 1) * (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 : Int) = (399638765548219017450104178820938586778495309499947180082850843323703192710032630350879723112866246733071904932963393451191052 : Int) * 1 * 398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH1)) = N3.frac (399638765548219017450104178820938586778495309499947180082850843323703192710032630350879723112866246733071904932963393451191052) (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399638765548219017450104178820938586778495309499947180082850843323703192710032630350879723112866246733071904932963393451191052 : Int) * 398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 = (399638765548219017450104178820938586778495309499947180082850843323703192710032630350879723112866246733071904932963393451191052 : Int) * 398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P07LogY ^ 2) * q11EdgeS000G017082P07LogH1)) = q11EdgeS000G017082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 0 5 q11EdgeS000G017082P07LogH1 q11EdgeS000G017082P07LogH0 q11EdgeS000G017082P07LogH1_exact hBridge32
theorem q11EdgeS000G017082P07LogP0_exact : (q11EdgeS000G017082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P07LogP0 := by
  have hBridge1 : q11EdgeS000G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P07LogP1_exact : (q11EdgeS000G017082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P07LogP1 := by
  have hBridge1 : q11EdgeS000G017082P07LogP1 = N3.frac (38789229014444704260481) (4008298067606187668136321) := rfl
  have hBridge2 : q11EdgeS000G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt4 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge8 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge10 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38789229014444704260481 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 1 * 4008298067606187668136321 := rfl
  have hBridge15 : (q11EdgeS000G017082P07LogP0 * (q11EdgeS000G017082P07LogY ^ 2)) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38789229014444704260481 : Int) * 4008298067606187668136321 = (38789229014444704260481 : Int) * 4008298067606187668136321 := rfl
  have hBridge19 : (q11EdgeS000G017082P07LogP0 * (q11EdgeS000G017082P07LogY ^ 2)) = q11EdgeS000G017082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 0 q11EdgeS000G017082P07LogP0 q11EdgeS000G017082P07LogP1 q11EdgeS000G017082P07LogP0_exact hBridge19
theorem q11EdgeS000G017082P07LogP2_exact : (q11EdgeS000G017082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P07LogP2 := by
  have hBridge1 : q11EdgeS000G017082P07LogP2 = N3.frac (1504604287535038883002795799470757953098351361) (16066453398775498206227569402583564442197439415041) := rfl
  have hBridge2 : q11EdgeS000G017082P07LogP1 = N3.frac (38789229014444704260481) (4008298067606187668136321) := rfl
  have hBridge3 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt4 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge8 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge10 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge9.trans hBridge8
  have hInt11 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16066453398775498206227569402583564442197439415041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38789229014444704260481 : Int) * (38789229014444704260481 : Int) * (16066453398775498206227569402583564442197439415041 : Int) = (1504604287535038883002795799470757953098351361 : Int) * 4008298067606187668136321 * 4008298067606187668136321 := rfl
  have hBridge15 : (q11EdgeS000G017082P07LogP1 * (q11EdgeS000G017082P07LogY ^ 2)) = N3.frac (1504604287535038883002795799470757953098351361) (16066453398775498206227569402583564442197439415041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16066453398775498206227569402583564442197439415041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16066453398775498206227569402583564442197439415041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1504604287535038883002795799470757953098351361 : Int) * 16066453398775498206227569402583564442197439415041 = (1504604287535038883002795799470757953098351361 : Int) * 16066453398775498206227569402583564442197439415041 := rfl
  have hBridge19 : (q11EdgeS000G017082P07LogP1 * (q11EdgeS000G017082P07LogY ^ 2)) = q11EdgeS000G017082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 1 q11EdgeS000G017082P07LogP1 q11EdgeS000G017082P07LogP2 q11EdgeS000G017082P07LogP1_exact hBridge19
theorem q11EdgeS000G017082P07LogP3_exact : (q11EdgeS000G017082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P07LogP3 := by
  have hBridge1 : q11EdgeS000G017082P07LogP3 = N3.frac (58362440285312032719195009620789788825552918394384739678653804864641) (64399134111596695548008522105429794224061362232531431708646785052885804161) := rfl
  have hBridge2 : q11EdgeS000G017082P07LogP2 = N3.frac (1504604287535038883002795799470757953098351361) (16066453398775498206227569402583564442197439415041) := rfl
  have hBridge3 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt4 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge8 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge10 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge9.trans hBridge8
  have hInt11 : (16066453398775498206227569402583564442197439415041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64399134111596695548008522105429794224061362232531431708646785052885804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1504604287535038883002795799470757953098351361 : Int) * (38789229014444704260481 : Int) * (64399134111596695548008522105429794224061362232531431708646785052885804161 : Int) = (58362440285312032719195009620789788825552918394384739678653804864641 : Int) * 16066453398775498206227569402583564442197439415041 * 4008298067606187668136321 := rfl
  have hBridge15 : (q11EdgeS000G017082P07LogP2 * (q11EdgeS000G017082P07LogY ^ 2)) = N3.frac (58362440285312032719195009620789788825552918394384739678653804864641) (64399134111596695548008522105429794224061362232531431708646785052885804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64399134111596695548008522105429794224061362232531431708646785052885804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64399134111596695548008522105429794224061362232531431708646785052885804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58362440285312032719195009620789788825552918394384739678653804864641 : Int) * 64399134111596695548008522105429794224061362232531431708646785052885804161 = (58362440285312032719195009620789788825552918394384739678653804864641 : Int) * 64399134111596695548008522105429794224061362232531431708646785052885804161 := rfl
  have hBridge19 : (q11EdgeS000G017082P07LogP2 * (q11EdgeS000G017082P07LogY ^ 2)) = q11EdgeS000G017082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 2 q11EdgeS000G017082P07LogP2 q11EdgeS000G017082P07LogP3 q11EdgeS000G017082P07LogP2_exact hBridge19
theorem q11EdgeS000G017082P07LogP4_exact : (q11EdgeS000G017082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P07LogP4 := by
  have hBridge1 : q11EdgeS000G017082P07LogP4 = N3.frac (2263834062068821963441662592063468906594109250058666507112581411678814457767921056210552321) (258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681) := rfl
  have hBridge2 : q11EdgeS000G017082P07LogP3 = N3.frac (58362440285312032719195009620789788825552918394384739678653804864641) (64399134111596695548008522105429794224061362232531431708646785052885804161) := rfl
  have hBridge3 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt4 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge8 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge10 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge9.trans hBridge8
  have hInt11 : (64399134111596695548008522105429794224061362232531431708646785052885804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58362440285312032719195009620789788825552918394384739678653804864641 : Int) * (38789229014444704260481 : Int) * (258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681 : Int) = (2263834062068821963441662592063468906594109250058666507112581411678814457767921056210552321 : Int) * 64399134111596695548008522105429794224061362232531431708646785052885804161 * 4008298067606187668136321 := rfl
  have hBridge15 : (q11EdgeS000G017082P07LogP3 * (q11EdgeS000G017082P07LogY ^ 2)) = N3.frac (2263834062068821963441662592063468906594109250058666507112581411678814457767921056210552321) (258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2263834062068821963441662592063468906594109250058666507112581411678814457767921056210552321 : Int) * 258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681 = (2263834062068821963441662592063468906594109250058666507112581411678814457767921056210552321 : Int) * 258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681 := rfl
  have hBridge19 : (q11EdgeS000G017082P07LogP3 * (q11EdgeS000G017082P07LogY ^ 2)) = q11EdgeS000G017082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 3 q11EdgeS000G017082P07LogP3 q11EdgeS000G017082P07LogP4 q11EdgeS000G017082P07LogP3_exact hBridge19
theorem q11EdgeS000G017082P07LogP5_exact : (q11EdgeS000G017082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P07LogP5 := by
  have hBridge1 : q11EdgeS000G017082P07LogP5 = N3.frac (87812377884288162421555799636645929221735784963783879098319641053239452057665655312160375321925143596138863126401) (1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601) := rfl
  have hBridge2 : q11EdgeS000G017082P07LogP4 = N3.frac (2263834062068821963441662592063468906594109250058666507112581411678814457767921056210552321) (258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681) := rfl
  have hBridge3 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt4 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge8 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge10 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge9.trans hBridge8
  have hInt11 : (258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2263834062068821963441662592063468906594109250058666507112581411678814457767921056210552321 : Int) * (38789229014444704260481 : Int) * (1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601 : Int) = (87812377884288162421555799636645929221735784963783879098319641053239452057665655312160375321925143596138863126401 : Int) * 258130924815024757985777071846701255585529929966380463873571186998313428959137397466855732257031681 * 4008298067606187668136321 := rfl
  have hBridge15 : (q11EdgeS000G017082P07LogP4 * (q11EdgeS000G017082P07LogY ^ 2)) = N3.frac (87812377884288162421555799636645929221735784963783879098319641053239452057665655312160375321925143596138863126401) (1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87812377884288162421555799636645929221735784963783879098319641053239452057665655312160375321925143596138863126401 : Int) * 1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601 = (87812377884288162421555799636645929221735784963783879098319641053239452057665655312160375321925143596138863126401 : Int) * 1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601 := rfl
  have hBridge19 : (q11EdgeS000G017082P07LogP4 * (q11EdgeS000G017082P07LogY ^ 2)) = q11EdgeS000G017082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 4 q11EdgeS000G017082P07LogP4 q11EdgeS000G017082P07LogP5 q11EdgeS000G017082P07LogP4_exact hBridge19
theorem q11EdgeS000G017082P07LogP6_exact : (q11EdgeS000G017082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P07LogP6 := by
  have hBridge1 : q11EdgeS000G017082P07LogP6 = N3.frac (3406174436056612863107067208944537321463635386021061662469501928710309021509004856622492316471094899229474011243729084652224236332058881) (4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921) := rfl
  have hBridge2 : q11EdgeS000G017082P07LogP5 = N3.frac (87812377884288162421555799636645929221735784963783879098319641053239452057665655312160375321925143596138863126401) (1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601) := rfl
  have hBridge3 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hInt4 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge8 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge10 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge9.trans hBridge8
  have hInt11 : (1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87812377884288162421555799636645929221735784963783879098319641053239452057665655312160375321925143596138863126401 : Int) * (38789229014444704260481 : Int) * (4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921 : Int) = (3406174436056612863107067208944537321463635386021061662469501928710309021509004856622492316471094899229474011243729084652224236332058881 : Int) * 1034665687125461853379024905783424333473951975282166712984197238611460565451260887470428779384890586899462278584520723785601 * 4008298067606187668136321 := rfl
  have hBridge15 : (q11EdgeS000G017082P07LogP5 * (q11EdgeS000G017082P07LogY ^ 2)) = N3.frac (3406174436056612863107067208944537321463635386021061662469501928710309021509004856622492316471094899229474011243729084652224236332058881) (4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3406174436056612863107067208944537321463635386021061662469501928710309021509004856622492316471094899229474011243729084652224236332058881 : Int) * 4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921 = (3406174436056612863107067208944537321463635386021061662469501928710309021509004856622492316471094899229474011243729084652224236332058881 : Int) * 4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921 := rfl
  have hBridge19 : (q11EdgeS000G017082P07LogP5 * (q11EdgeS000G017082P07LogY ^ 2)) = q11EdgeS000G017082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07LogY ^ 2) 5 q11EdgeS000G017082P07LogP5 q11EdgeS000G017082P07LogP6 q11EdgeS000G017082P07LogP5_exact hBridge19
def q11EdgeS000G017082P07LogPositive : QI := ⟨((545097155971 : Rat) / 1099511627776), ((272548577987 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082P07LogPositive_exact : logPos q11EdgeS000G017082P07LogArgument q11EdgeS000G017082P07LogK = q11EdgeS000G017082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P07LogArgument q11EdgeS000G017082P07LogK q11EdgeS000G017082P07LogDown q11EdgeS000G017082P07LogUp q11EdgeS000G017082P07LogY q11EdgeS000G017082P07LogH0 q11EdgeS000G017082P07LogP6 q11EdgeS000G017082P07LogPositive
    q11EdgeS000G017082P07LogDown_exact q11EdgeS000G017082P07LogUp_exact q11EdgeS000G017082P07LogY_exact q11EdgeS000G017082P07LogH0_exact q11EdgeS000G017082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P07LogDown = N3.frac (902561814335) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P07LogUp = N3.frac (14102528349) (17179869184) := rfl
  have hBridge6 : q11EdgeS000G017082P07LogY = N3.frac (-196949813441) (2002073442111) := rfl
  have hBridge7 : q11EdgeS000G017082P07LogH0 = N3.frac (399638765548219017450104178820938586778495309499947180082850843323703192710032630350879723112866246733071904932963393451191052) (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385) := rfl
  have hBridge8 : q11EdgeS000G017082P07LogP6 = N3.frac (3406174436056612863107067208944537321463635386021061662469501928710309021509004856622492316471094899229474011243729084652224236332058881) (4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902561814335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902561814334 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2002073442111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002073442110 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-196949813441 : Int) * 1 < (0 : Int) * 2002073442111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196949813440 rfl
  have hBridge16 : q11EdgeS000G017082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082P07LogY) = N3.frac (196949813441) (2002073442111) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-196949813441) (2002073442111))
  have hInt18 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-196949813441 : Int) * (399638765548219017450104178820938586778495309499947180082850843323703192710032630350879723112866246733071904932963393451191052 : Int) * (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 : Int) = (-78708780318513273576606341544798358010542840396708152116671504516032864177496997756628275837308743080864387401385627951494358830648529932 : Int) * 2002073442111 * 398346289543302813550924588726618368387471510483634184498915936865412317698735441676115080063182875956292977255040478657456385 := rfl
  have hBridge22 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0) = N3.frac (-78708780318513273576606341544798358010542840396708152116671504516032864177496997756628275837308743080864387401385627951494358830648529932) (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78708780318513273576606341544798358010542840396708152116671504516032864177496997756628275837308743080864387401385627951494358830648529932 : Int) * (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 : Int) = (-157417560637026547153212683089596716021085680793416304233343009032065728354993995513256551674617486161728774802771255902988717661297059864 : Int) * 1 * 797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) = N3.frac (-157417560637026547153212683089596716021085680793416304233343009032065728354993995513256551674617486161728774802771255902988717661297059864) (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8303096028278276902397936588678988222278678354235190846563087122053965192274999748462342176148070554606065841487394091572552978425892411927049444488486771527231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196949813441 : Int) * (3406174436056612863107067208944537321463635386021061662469501928710309021509004856622492316471094899229474011243729084652224236332058881 : Int) * (8303096028278276902397936588678988222278678354235190846563087122053965192274999748462342176148070554606065841487394091572552978425892411927049444488486771527231 : Int) = (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521 : Int) * 2002073442111 * 4147248474323417113560630953653975989569660861318672090430094482026611241951655587970038316847817364651879795532013972077103966461453051755644913921 := rfl
  have hBridge32 : ((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) = N3.frac (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521) (8303096028278276902397936588678988222278678354235190846563087122053965192274999748462342176148070554606065841487394091572552978425892411927049444488486771527231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2002073442111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-196949813441 : Int) * (-196949813441 : Int) * (4008298067606187668136321 : Int) = (38789229014444704260481 : Int) * 2002073442111 * 2002073442111 := rfl
  have hBridge37 : (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) = N3.frac (38789229014444704260481) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082P07LogY ^ 2) = (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogY) := pow_two q11EdgeS000G017082P07LogY
  have hBridge39 : (q11EdgeS000G017082P07LogY ^ 2) = N3.frac (38789229014444704260481) (4008298067606187668136321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4008298067606187668136321 - (38789229014444704260481 : Int) * 1) * (4008298067606187668136321 : Int) = (3969508838591742963875840 : Int) * 1 * 4008298067606187668136321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2)) = N3.frac (3969508838591742963875840) (4008298067606187668136321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8303096028278276902397936588678988222278678354235190846563087122053965192274999748462342176148070554606065841487394091572552978425892411927049444488486771527231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4008298067606187668136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8222745044409914662279191283876754375992520314936128095402216482617860560678343904251054530039574810045280778782181848671352455023544154098745640925930968842240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3969508838591742963875840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521 : Int) * 4008298067606187668136321 * (8222745044409914662279191283876754375992520314936128095402216482617860560678343904251054530039574810045280778782181848671352455023544154098745640925930968842240 : Int) = (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521 : Int) * 8303096028278276902397936588678988222278678354235190846563087122053965192274999748462342176148070554606065841487394091572552978425892411927049444488486771527231 * (3969508838591742963875840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))) = N3.frac (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521) (8222745044409914662279191283876754375992520314936128095402216482617860560678343904251054530039574810045280778782181848671352455023544154098745640925930968842240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8222745044409914662279191283876754375992520314936128095402216482617860560678343904251054530039574810045280778782181848671352455023544154098745640925930968842240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521 : Int) * (4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120 : Int) = (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521 : Int) * 1 * 8222745044409914662279191283876754375992520314936128095402216482617860560678343904251054530039574810045280778782181848671352455023544154098745640925930968842240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2)))) = N3.frac (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521) (4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G017082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G017082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G017082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((14102528349 : Int) * 1099511627776 - (902561814335 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G017082P07LogUp - q11EdgeS000G017082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902561814335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902561814335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902561814335 : Int) = (1 : Int) * 1099511627776 * (902561814335 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082P07LogUp - q11EdgeS000G017082P07LogDown) / q11EdgeS000G017082P07LogDown) = N3.frac (1) (902561814335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (316575684209781714497748864429255043475712032125040931672985334580787631586116240313665599406523630186743309983114001173847069518406449932801707175648342300426240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157417560637026547153212683089596716021085680793416304233343009032065728354993995513256551674617486161728774802771255902988717661297059864 : Int) * 4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120 - (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521 : Int) * 797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735) * (316575684209781714497748864429255043475712032125040931672985334580787631586116240313665599406523630186743309983114001173847069518406449932801707175648342300426240 : Int) = (-62487039829874507383595155547935146849473946773311538097947164653151680236324034124849607478582517965337839762550370241620903706562494975808076835745224440231693 : Int) * 797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 * 4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) = N3.frac (-62487039829874507383595155547935146849473946773311538097947164653151680236324034124849607478582517965337839762550370241620903706562494975808076835745224440231693) (316575684209781714497748864429255043475712032125040931672985334580787631586116240313665599406523630186743309983114001173847069518406449932801707175648342300426240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (316575684209781714497748864429255043475712032125040931672985334580787631586116240313665599406523630186743309983114001173847069518406449932801707175648342300426240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30191009922960444879317175333905701015063479626182645003603490312651408346759437590948638859417307871507960317908668630013186408844609254150553433956941824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62487039829874507383595155547935146849473946773311538097947164653151680236324034124849607478582517965337839762550370241620903706562494975808076835745224440231693 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 316575684209781714497748864429255043475712032125040931672985334580787631586116240313665599406523630186743309983114001173847069518406449932801707175648342300426240) * (30191009922960444879317175333905701015063479626182645003603490312651408346759437590948638859417307871507960317908668630013186408844609254150553433956941824000000000000000000000 : Int) = (14967584906956795299990586227595905178002629014210257723655814238767383328286530051500747573549578008186417065558339261111964866052588695397131421721683452525873971080637028483 : Int) * 316575684209781714497748864429255043475712032125040931672985334580787631586116240313665599406523630186743309983114001173847069518406449932801707175648342300426240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) + ((q11EdgeS000G017082P07LogK : Rat) * L2.lo)) = N3.frac (14967584906956795299990586227595905178002629014210257723655814238767383328286530051500747573549578008186417065558339261111964866052588695397131421721683452525873971080637028483) (30191009922960444879317175333905701015063479626182645003603490312651408346759437590948638859417307871507960317908668630013186408844609254150553433956941824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (105525228069927238165916288143085014491904010708346977224328444860262543862038746771221866468841210062247769994371333724615689839468816644267235725216114100142080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157417560637026547153212683089596716021085680793416304233343009032065728354993995513256551674617486161728774802771255902988717661297059864 : Int) * 4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120 + (670845419728853287103297758410275191978324834342494113720125716211685043519657762813362815093438071872251601163010379603401259711297690740377219521 : Int) * 797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735) * (105525228069927238165916288143085014491904010708346977224328444860262543862038746771221866468841210062247769994371333724615689839468816644267235725216114100142080 : Int) = (-20829013276590399062985637380573746331559588131248958691152806853212926958675811542715860061036420030604483433160681165013933369367857060604178997123735449475153 : Int) * 797518527058105310113490445938487863166583715561917914092291069468170398636365552028449601556250891828287821764575123430370736812804828735 * 4111372522204957331139595641938377187996260157468064047701108241308930280339171952125527265019787405022640389391090924335676227511772077049372820462965484421120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) = N3.frac (-20829013276590399062985637380573746331559588131248958691152806853212926958675811542715860061036420030604483433160681165013933369367857060604178997123735449475153) (105525228069927238165916288143085014491904010708346977224328444860262543862038746771221866468841210062247769994371333724615689839468816644267235725216114100142080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (105525228069927238165916288143085014491904010708346977224328444860262543862038746771221866468841210062247769994371333724615689839468816644267235725216114100142080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902561814335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21105045613985447633183257628617002898380802141669395444865688972052508772407749354244373293768242012449553998874266744923137967893763328853447145043222820028416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20829013276590399062985637380573746331559588131248958691152806853212926958675811542715860061036420030604483433160681165013933369367857060604178997123735449475153 : Int) * 902561814335 + (1 : Int) * 105525228069927238165916288143085014491904010708346977224328444860262543862038746771221866468841210062247769994371333724615689839468816644267235725216114100142080) * (21105045613985447633183257628617002898380802141669395444865688972052508772407749354244373293768242012449553998874266744923137967893763328853447145043222820028416 : Int) = (-4165802655294696322094002802246554248831628268425836793831989142689515805514252017086499769572100714385731565541416967947015864417145730898750372132944083256541 : Int) * 105525228069927238165916288143085014491904010708346977224328444860262543862038746771221866468841210062247769994371333724615689839468816644267235725216114100142080 * 902561814335 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) + ((q11EdgeS000G017082P07LogUp - q11EdgeS000G017082P07LogDown) / q11EdgeS000G017082P07LogDown)) = N3.frac (-4165802655294696322094002802246554248831628268425836793831989142689515805514252017086499769572100714385731565541416967947015864417145730898750372132944083256541) (21105045613985447633183257628617002898380802141669395444865688972052508772407749354244373293768242012449553998874266744923137967893763328853447145043222820028416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21105045613985447633183257628617002898380802141669395444865688972052508772407749354244373293768242012449553998874266744923137967893763328853447145043222820028416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10063669974320148293105725111301900338354493208727548334534496770883802782253145863649546286472435957169320105969556210004395469614869751383517811318980608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4165802655294696322094002802246554248831628268425836793831989142689515805514252017086499769572100714385731565541416967947015864417145730898750372132944083256541 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 21105045613985447633183257628617002898380802141669395444865688972052508772407749354244373293768242012449553998874266744923137967893763328853447145043222820028416) * (10063669974320148293105725111301900338354493208727548334534496770883802782253145863649546286472435957169320105969556210004395469614869751383517811318980608000000000000000000000 : Int) = (4989194969000032693142286257436200889294628105907395466561134028664635387856070345432198125311862519104841120662201272430413747283554568358996489839611979181737516980938875519 : Int) * 21105045613985447633183257628617002898380802141669395444865688972052508772407749354244373293768242012449553998874266744923137967893763328853447145043222820028416 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) + ((q11EdgeS000G017082P07LogUp - q11EdgeS000G017082P07LogDown) / q11EdgeS000G017082P07LogDown)) + ((q11EdgeS000G017082P07LogK : Rat) * L2.hi)) = N3.frac (4989194969000032693142286257436200889294628105907395466561134028664635387856070345432198125311862519104841120662201272430413747283554568358996489839611979181737516980938875519) (10063669974320148293105725111301900338354493208727548334534496770883802782253145863649546286472435957169320105969556210004395469614869751383517811318980608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30191009922960444879317175333905701015063479626182645003603490312651408346759437590948638859417307871507960317908668630013186408844609254150553433956941824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545097155971 : Int) * 30191009922960444879317175333905701015063479626182645003603490312651408346759437590948638859417307871507960317908668630013186408844609254150553433956941824000000000000000000000 ≤ (14967584906956795299990586227595905178002629014210257723655814238767383328286530051500747573549578008186417065558339261111964866052588695397131421721683452525873971080637028483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25577190352373105615311002603667081562504685990705079238471676954146836930757382072430987006638609026134618529212821974536255582462003952608532186626077595900368942363005943808 rfl
  have hInt115 : (14967584906956795299990586227595905178002629014210257723655814238767383328286530051500747573549578008186417065558339261111964866052588695397131421721683452525873971080637028483 : Int) * 1099511627776 < ((545097155971 : Int)+1) * 30191009922960444879317175333905701015063479626182645003603490312651408346759437590948638859417307871507960317908668630013186408844609254150553433956941824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4613819570587339264006172730238619452558793635477565765131813358504571416002055518517651852778698845373341788695846655476930826382605301542021247330864228099631057636994056191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) + ((q11EdgeS000G017082P07LogK : Rat) * L2.lo))) = N3.frac (545097155971) 1099511627776 := root129_rdn_cert (545097155971 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10063669974320148293105725111301900338354493208727548334534496770883802782253145863649546286472435957169320105969556210004395469614869751383517811318980608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545097155974 : Int)-1) * 10063669974320148293105725111301900338354493208727548334534496770883802782253145863649546286472435957169320105969556210004395469614869751383517811318980608000000000000000000000 < (4989194969000032693142286257436200889294628105907395466561134028664635387856070345432198125311862519104841120662201272430413747283554568358996489839611979181737516980938875519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4269026670551113717237470430354662415670451583548484206044808649946601101222243875433223112909329607104878290945950648677742581740154739456055060002870243680544186654726815743 rfl
  have hInt119 : (4989194969000032693142286257436200889294628105907395466561134028664635387856070345432198125311862519104841120662201272430413747283554568358996489839611979181737516980938875519 : Int) * 1099511627776 ≤ (545097155974 : Int) * 10063669974320148293105725111301900338354493208727548334534496770883802782253145863649546286472435957169320105969556210004395469614869751383517811318980608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5794643303769034575868254680947237922684041625179064128489688120937201681030901988216323173563106350064441815023605561326652887874715011927462751316110364319455813345273184256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) + ((q11EdgeS000G017082P07LogUp - q11EdgeS000G017082P07LogDown) / q11EdgeS000G017082P07LogDown)) + ((q11EdgeS000G017082P07LogK : Rat) * L2.hi))) = N3.frac (545097155974) 1099511627776 := root129_rup_cert (545097155974 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082P07LogPositive.lo = N3.frac (545097155971) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G017082P07LogPositive.hi = N3.frac (272548577987) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545097155971 : Int) * 1099511627776 = (545097155971 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) + ((q11EdgeS000G017082P07LogK : Rat) * L2.lo))) = q11EdgeS000G017082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545097155974 : Int) * 549755813888 = (272548577987 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082P07LogY * q11EdgeS000G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P07LogY) * q11EdgeS000G017082P07LogP6) / ((1 : Rat) - (q11EdgeS000G017082P07LogY ^ 2))))) + ((q11EdgeS000G017082P07LogUp - q11EdgeS000G017082P07LogDown) / q11EdgeS000G017082P07LogDown)) + ((q11EdgeS000G017082P07LogK : Rat) * L2.hi))) = q11EdgeS000G017082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082P07LogValue : QI := ⟨((545097155971 : Rat) / 1099511627776), ((272548577987 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082P07LogValue_exact : logI q11EdgeS000G017082P07LogArgument = q11EdgeS000G017082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P07LogArgument q11EdgeS000G017082P07LogK q11EdgeS000G017082P07LogPositive q11EdgeS000G017082P07LogValue q11EdgeS000G017082P07LogK_exact q11EdgeS000G017082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P07LogArgument = N3.frac (40096241525079268788121712586136427089289) (24422861175112179509121985011242625390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24422861175112179509121985011242625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24422861175112179509121985011242625390624 rfl
  have hInt7 : (0 : Int) * 24422861175112179509121985011242625390625 < (40096241525079268788121712586136427089289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40096241525079268788121712586136427089288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P07LogPositive.lo = N3.frac (545097155971) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082P07LogPositive.hi = N3.frac (272548577987) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G017082P07LogValue.lo = N3.frac (545097155971) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082P07LogValue.hi = N3.frac (272548577987) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545097155971 : Int) * 1099511627776 = (545097155971 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082P07LogPositive.lo = q11EdgeS000G017082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272548577987 : Int) * 549755813888 = (272548577987 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G017082P07LogPositive.hi = q11EdgeS000G017082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P07AtanMagnitude : Rat := ((4655415093226091081 : Rat) / 111696896875000000)
def q11EdgeS000G017082P07AtanReduced : Rat := ((111696896875000000 : Rat) / 4655415093226091081)
def q11EdgeS000G017082P07AtanRatio : Rat := ((111696896875000000 : Rat) / 4655415093226091081)
def q11EdgeS000G017082P07AtanDown : Rat := ((26380469719 : Rat) / 1099511627776)
def q11EdgeS000G017082P07AtanUp : Rat := ((3297558715 : Rat) / 137438953472)
def q11EdgeS000G017082P07AtanIndex : Nat := 0
theorem q11EdgeS000G017082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P07AtanArgument = q11EdgeS000G017082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P07AtanArgument = N3.frac (4655415093226091081) (111696896875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (111696896875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111696896874999999 rfl
  have hInt5 : (0 : Int) * 111696896875000000 ≤ (4655415093226091081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4655415093226091081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P07AtanMagnitude = N3.frac (4655415093226091081) (111696896875000000) := rfl
  have hInt8 : (111696896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111696896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4655415093226091081 : Int) * 111696896875000000 = (4655415093226091081 : Int) * 111696896875000000 := rfl
  have hBridge11 : q11EdgeS000G017082P07AtanArgument = q11EdgeS000G017082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P07AtanMagnitude = q11EdgeS000G017082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P07AtanMagnitude = N3.frac (4655415093226091081) (111696896875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (111696896875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111696896874999999 rfl
  have hInt5 : (1 : Int) * 111696896875000000 < (4655415093226091081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4543718196351091080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (111696896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 111696896875000000 * (4655415093226091081 : Int) = (111696896875000000 : Int) * 1 * (4655415093226091081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P07AtanMagnitude) = N3.frac (111696896875000000) (4655415093226091081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P07AtanReduced = N3.frac (111696896875000000) (4655415093226091081) := rfl
  have hInt14 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (111696896875000000 : Int) * 4655415093226091081 = (111696896875000000 : Int) * 4655415093226091081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P07AtanMagnitude) = q11EdgeS000G017082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P07AtanIndex_exact : atIdx q11EdgeS000G017082P07AtanReduced = q11EdgeS000G017082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P07AtanReduced = N3.frac (111696896875000000) (4655415093226091081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4655415093226091081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655415093226091080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (111696896875000000 : Int) * 8 < (1 : Int) * 4655415093226091081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3761839918226091080 rfl
  have hBridge13 : q11EdgeS000G017082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P07AtanIndex]
theorem q11EdgeS000G017082P07AtanRatio_exact : (q11EdgeS000G017082P07AtanReduced - (q11EdgeS000G017082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P07AtanReduced * ((q11EdgeS000G017082P07AtanIndex : Rat) / 4)) = q11EdgeS000G017082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P07AtanReduced = N3.frac (111696896875000000) (4655415093226091081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((111696896875000000 : Int) * 1 - (0 : Int) * 4655415093226091081) * (4655415093226091081 : Int) = (111696896875000000 : Int) * 4655415093226091081 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P07AtanReduced - ((q11EdgeS000G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (111696896875000000) (4655415093226091081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111696896875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4655415093226091081 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P07AtanReduced * ((q11EdgeS000G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P07AtanReduced * ((q11EdgeS000G017082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (111696896875000000 : Int) * 1 * (4655415093226091081 : Int) = (111696896875000000 : Int) * 4655415093226091081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P07AtanReduced - ((q11EdgeS000G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P07AtanReduced * ((q11EdgeS000G017082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (111696896875000000) (4655415093226091081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P07AtanRatio = N3.frac (111696896875000000) (4655415093226091081) := rfl
  have hInt35 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4655415093226091081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (111696896875000000 : Int) * 4655415093226091081 = (111696896875000000 : Int) * 4655415093226091081 := rfl
  have hBridge38 : ((q11EdgeS000G017082P07AtanReduced - ((q11EdgeS000G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P07AtanReduced * ((q11EdgeS000G017082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P07AtanDown_exact : rdn q11EdgeS000G017082P07AtanRatio = q11EdgeS000G017082P07AtanDown := by
  have hBridge1 : q11EdgeS000G017082P07AtanRatio = N3.frac (111696896875000000) (4655415093226091081) := rfl
  have hInt2 : 0 < (4655415093226091081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26380469719 : Int) * 4655415093226091081 ≤ (111696896875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4332799816943523761 rfl
  have hInt4 : (111696896875000000 : Int) * 1099511627776 < ((26380469719 : Int)+1) * 4655415093226091081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322615276282567319 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P07AtanRatio) = N3.frac (26380469719) 1099511627776 := root129_rdn_cert (26380469719 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26380469719 : Int) * 1099511627776 = (26380469719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P07AtanRatio) = q11EdgeS000G017082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P07AtanUp_exact : rup q11EdgeS000G017082P07AtanRatio = q11EdgeS000G017082P07AtanUp := by
  have hBridge1 : q11EdgeS000G017082P07AtanRatio = N3.frac (111696896875000000) (4655415093226091081) := rfl
  have hInt2 : 0 < (4655415093226091081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26380469720 : Int)-1) * 4655415093226091081 < (111696896875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4332799816943523760 rfl
  have hInt4 : (111696896875000000 : Int) * 1099511627776 ≤ (26380469720 : Int) * 4655415093226091081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322615276282567320 rfl
  have hBridge5 : (rup q11EdgeS000G017082P07AtanRatio) = N3.frac (26380469720) 1099511627776 := root129_rup_cert (26380469720 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P07AtanUp = N3.frac (3297558715) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26380469720 : Int) * 137438953472 = (3297558715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P07AtanRatio) = q11EdgeS000G017082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P07AtanH0 : Rat := ((8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G017082P07AtanH1 : Rat := ((2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G017082P07AtanH2 : Rat := ((1223921775892513413925297789419644118089924445909721203002630663166877859893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G017082P07AtanH3 : Rat := ((144623910447432689896539118642180637474857179922975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G017082P07AtanH4 : Rat := ((13291920653117565238317287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P07AtanP1 : Rat := ((695929182595075938961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082P07AtanP2 : Rat := ((484317427187450547212136692934315797759521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082P07AtanP3 : Rat := ((337050631219112667725542552923979076267430189891664739152597681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082P07AtanP4 : Rat := ((234563370277471462466185840238603301656306190155569361929011602832074146483346149441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082P07AtanP5 : Rat := ((163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082P07AtanP6 : Rat := ((113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082P07AtanH6_exact : hsum (-q11EdgeS000G017082P07AtanDown ^ 2) 6 0 = q11EdgeS000G017082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge8 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (-695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P07AtanH5_exact : hsum (-q11EdgeS000G017082P07AtanDown ^ 2) 5 1 = q11EdgeS000G017082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge8 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (-695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-695929182595075938961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH6)) = q11EdgeS000G017082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P07AtanDown ^ 2) 5 0 q11EdgeS000G017082P07AtanH6 q11EdgeS000G017082P07AtanH5 q11EdgeS000G017082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b7dc9e2166c3578 : q11EdgeS000G017082P07AtanH4 = N3.frac (13291920653117565238317287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanH4_exact : hsum (-q11EdgeS000G017082P07AtanDown ^ 2) 4 2 = q11EdgeS000G017082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge8 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (-695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P07AtanH4 = N3.frac (13291920653117565238317287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b7dc9e2166c3578
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-695929182595075938961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-695929182595075938961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH5) = N3.frac (-695929182595075938961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-695929182595075938961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291920653117565238317287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH5)) = N3.frac (13291920653117565238317287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291920653117565238317287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291920653117565238317287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH5)) = q11EdgeS000G017082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P07AtanDown ^ 2) 4 1 q11EdgeS000G017082P07AtanH5 q11EdgeS000G017082P07AtanH4 q11EdgeS000G017082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1a4990f83a9154c : q11EdgeS000G017082P07AtanH3 = N3.frac (144623910447432689896539118642180637474857179922975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanH3_exact : hsum (-q11EdgeS000G017082P07AtanDown ^ 2) 3 3 = q11EdgeS000G017082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge8 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (-695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P07AtanH3 = N3.frac (144623910447432689896539118642180637474857179922975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1a4990f83a9154c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P07AtanH4 = N3.frac (13291920653117565238317287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b7dc9e2166c3578
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-695929182595075938961 : Int) * (13291920653117565238317287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9250235475242715089382828104483067297163118807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH4) = N3.frac (-9250235475242715089382828104483067297163118807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9250235475242715089382828104483067297163118807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144623910447432689896539118642180637474857179922975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH4)) = N3.frac (144623910447432689896539118642180637474857179922975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144623910447432689896539118642180637474857179922975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144623910447432689896539118642180637474857179922975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH4)) = q11EdgeS000G017082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P07AtanDown ^ 2) 3 2 q11EdgeS000G017082P07AtanH4 q11EdgeS000G017082P07AtanH3 q11EdgeS000G017082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9dab99ed89a37c36 : q11EdgeS000G017082P07AtanH2 = N3.frac (1223921775892513413925297789419644118089924445909721203002630663166877859893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanH2_exact : hsum (-q11EdgeS000G017082P07AtanDown ^ 2) 2 4 = q11EdgeS000G017082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge8 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (-695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P07AtanH2 = N3.frac (1223921775892513413925297789419644118089924445909721203002630663166877859893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dab99ed89a37c36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P07AtanH3 = N3.frac (144623910447432689896539118642180637474857179922975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1a4990f83a9154c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-695929182595075938961 : Int) * (144623910447432689896539118642180637474857179922975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-100647999781385295185475719039682675704378925016546995128486865781528975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH3) = N3.frac (-100647999781385295185475719039682675704378925016546995128486865781528975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-100647999781385295185475719039682675704378925016546995128486865781528975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223921775892513413925297789419644118089924445909721203002630663166877859893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH3)) = N3.frac (1223921775892513413925297789419644118089924445909721203002630663166877859893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223921775892513413925297789419644118089924445909721203002630663166877859893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223921775892513413925297789419644118089924445909721203002630663166877859893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH3)) = q11EdgeS000G017082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P07AtanDown ^ 2) 2 3 q11EdgeS000G017082P07AtanH3 q11EdgeS000G017082P07AtanH2 q11EdgeS000G017082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c99856bd478dd0b2 : q11EdgeS000G017082P07AtanH1 = N3.frac (2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanH1_exact : hsum (-q11EdgeS000G017082P07AtanDown ^ 2) 1 5 = q11EdgeS000G017082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge8 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (-695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P07AtanH1 = N3.frac (2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c99856bd478dd0b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P07AtanH2 = N3.frac (1223921775892513413925297789419644118089924445909721203002630663166877859893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dab99ed89a37c36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-695929182595075938961 : Int) * (1223921775892513413925297789419644118089924445909721203002630663166877859893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-851762881057190580081111933299105420583864896914578078136951701980363772966366057836629177991173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH2) = N3.frac (-851762881057190580081111933299105420583864896914578078136951701980363772966366057836629177991173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-851762881057190580081111933299105420583864896914578078136951701980363772966366057836629177991173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH2)) = N3.frac (2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH2)) = q11EdgeS000G017082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P07AtanDown ^ 2) 1 4 q11EdgeS000G017082P07AtanH2 q11EdgeS000G017082P07AtanH1 q11EdgeS000G017082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_944ca6eec1adebca : q11EdgeS000G017082P07AtanH0 = N3.frac (8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanH0_exact : hsum (-q11EdgeS000G017082P07AtanDown ^ 2) 0 6 = q11EdgeS000G017082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge8 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (-695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P07AtanH0 = N3.frac (8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_944ca6eec1adebca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P07AtanH1 = N3.frac (2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c99856bd478dd0b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-695929182595075938961 : Int) * (2466213263607593954586168958692533586945539858425019371210696105332683419503673469218684581233754107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1716309780647567403322658894712078373948286479373766002564133499172579006247426668571366090018072104696619779050015062827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH1) = N3.frac (-1716309780647567403322658894712078373948286479373766002564133499172579006247426668571366090018072104696619779050015062827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1716309780647567403322658894712078373948286479373766002564133499172579006247426668571366090018072104696619779050015062827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH1)) = N3.frac (8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P07AtanDown ^ 2)) * q11EdgeS000G017082P07AtanH1)) = q11EdgeS000G017082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P07AtanDown ^ 2) 0 5 q11EdgeS000G017082P07AtanH1 q11EdgeS000G017082P07AtanH0 q11EdgeS000G017082P07AtanH1_exact hBridge33
theorem q11EdgeS000G017082P07AtanP0_exact : (q11EdgeS000G017082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9adada496171524a : q11EdgeS000G017082P07AtanP1 = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanP1_exact : (q11EdgeS000G017082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P07AtanP1 = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9adada496171524a
  have hBridge2 : q11EdgeS000G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge10 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (695929182595075938961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P07AtanP0 * (q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (695929182595075938961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (695929182595075938961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P07AtanP0 * (q11EdgeS000G017082P07AtanDown ^ 2)) = q11EdgeS000G017082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07AtanDown ^ 2) 0 q11EdgeS000G017082P07AtanP0 q11EdgeS000G017082P07AtanP1 q11EdgeS000G017082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4d07f84a95f9cda : q11EdgeS000G017082P07AtanP2 = N3.frac (484317427187450547212136692934315797759521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanP2_exact : (q11EdgeS000G017082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P07AtanP2 = N3.frac (484317427187450547212136692934315797759521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4d07f84a95f9cda
  have hBridge2 : q11EdgeS000G017082P07AtanP1 = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9adada496171524a
  have hBridge3 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge10 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (695929182595075938961 : Int) * (695929182595075938961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (484317427187450547212136692934315797759521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P07AtanP1 * (q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (484317427187450547212136692934315797759521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (484317427187450547212136692934315797759521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (484317427187450547212136692934315797759521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P07AtanP1 * (q11EdgeS000G017082P07AtanDown ^ 2)) = q11EdgeS000G017082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07AtanDown ^ 2) 1 q11EdgeS000G017082P07AtanP1 q11EdgeS000G017082P07AtanP2 q11EdgeS000G017082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f862191c1ad219a5 : q11EdgeS000G017082P07AtanP3 = N3.frac (337050631219112667725542552923979076267430189891664739152597681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanP3_exact : (q11EdgeS000G017082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P07AtanP3 = N3.frac (337050631219112667725542552923979076267430189891664739152597681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f862191c1ad219a5
  have hBridge2 : q11EdgeS000G017082P07AtanP2 = N3.frac (484317427187450547212136692934315797759521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4d07f84a95f9cda
  have hBridge3 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge10 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (484317427187450547212136692934315797759521 : Int) * (695929182595075938961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (337050631219112667725542552923979076267430189891664739152597681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P07AtanP2 * (q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (337050631219112667725542552923979076267430189891664739152597681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (337050631219112667725542552923979076267430189891664739152597681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (337050631219112667725542552923979076267430189891664739152597681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P07AtanP2 * (q11EdgeS000G017082P07AtanDown ^ 2)) = q11EdgeS000G017082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07AtanDown ^ 2) 2 q11EdgeS000G017082P07AtanP2 q11EdgeS000G017082P07AtanP3 q11EdgeS000G017082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c259f14977cc4a21 : q11EdgeS000G017082P07AtanP4 = N3.frac (234563370277471462466185840238603301656306190155569361929011602832074146483346149441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanP4_exact : (q11EdgeS000G017082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P07AtanP4 = N3.frac (234563370277471462466185840238603301656306190155569361929011602832074146483346149441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c259f14977cc4a21
  have hBridge2 : q11EdgeS000G017082P07AtanP3 = N3.frac (337050631219112667725542552923979076267430189891664739152597681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f862191c1ad219a5
  have hBridge3 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge10 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (337050631219112667725542552923979076267430189891664739152597681 : Int) * (695929182595075938961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (234563370277471462466185840238603301656306190155569361929011602832074146483346149441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P07AtanP3 * (q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (234563370277471462466185840238603301656306190155569361929011602832074146483346149441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234563370277471462466185840238603301656306190155569361929011602832074146483346149441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (234563370277471462466185840238603301656306190155569361929011602832074146483346149441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P07AtanP3 * (q11EdgeS000G017082P07AtanDown ^ 2)) = q11EdgeS000G017082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07AtanDown ^ 2) 3 q11EdgeS000G017082P07AtanP3 q11EdgeS000G017082P07AtanP4 q11EdgeS000G017082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d26f5f6cf0c6ebde : q11EdgeS000G017082P07AtanP5 = N3.frac (163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanP5_exact : (q11EdgeS000G017082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P07AtanP5 = N3.frac (163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d26f5f6cf0c6ebde
  have hBridge2 : q11EdgeS000G017082P07AtanP4 = N3.frac (234563370277471462466185840238603301656306190155569361929011602832074146483346149441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c259f14977cc4a21
  have hBridge3 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge10 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234563370277471462466185840238603301656306190155569361929011602832074146483346149441 : Int) * (695929182595075938961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P07AtanP4 * (q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P07AtanP4 * (q11EdgeS000G017082P07AtanDown ^ 2)) = q11EdgeS000G017082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07AtanDown ^ 2) 4 q11EdgeS000G017082P07AtanP4 q11EdgeS000G017082P07AtanP5 q11EdgeS000G017082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_705ecb77bfbbac22 : q11EdgeS000G017082P07AtanP6 = N3.frac (113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanP6_exact : (q11EdgeS000G017082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P07AtanP6 = N3.frac (113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_705ecb77bfbbac22
  have hBridge2 : q11EdgeS000G017082P07AtanP5 = N3.frac (163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d26f5f6cf0c6ebde
  have hBridge3 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26380469719 : Int) * (26380469719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (695929182595075938961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P07AtanDown ^ 2) = (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanDown) := pow_two q11EdgeS000G017082P07AtanDown
  have hBridge10 : (q11EdgeS000G017082P07AtanDown ^ 2) = N3.frac (695929182595075938961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163239494543946845716159464089181288136482008068822971405261039540904469907463391929074753289786900270801 : Int) * (695929182595075938961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P07AtanP5 * (q11EdgeS000G017082P07AtanDown ^ 2)) = N3.frac (113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P07AtanP5 * (q11EdgeS000G017082P07AtanDown ^ 2)) = q11EdgeS000G017082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P07AtanDown ^ 2) 5 q11EdgeS000G017082P07AtanP5 q11EdgeS000G017082P07AtanP6 q11EdgeS000G017082P07AtanP5_exact hBridge19
def q11EdgeS000G017082P07AtanSeries : QI := ⟨((3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Rat) / (45045 * 2 ^ 520)), ((3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G017082P07AtanShifted : QI := ⟨((3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Rat) / (45045 * 2 ^ 520)), ((3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G017082P07AtanPositive : QI := ⟨((4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G017082P07AtanValue : QI := ⟨((1700733416763 : Rat) / 1099511627776), ((1700733416765 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_862e29b34a5b9efe : q11EdgeS000G017082P07AtanSeries.lo = N3.frac (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b68869097e9196ed : q11EdgeS000G017082P07AtanSeries.hi = N3.frac (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanSeries_exact : atser q11EdgeS000G017082P07AtanRatio = q11EdgeS000G017082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P07AtanRatio q11EdgeS000G017082P07AtanDown q11EdgeS000G017082P07AtanUp q11EdgeS000G017082P07AtanH0 q11EdgeS000G017082P07AtanP6 q11EdgeS000G017082P07AtanSeries
    q11EdgeS000G017082P07AtanDown_exact q11EdgeS000G017082P07AtanUp_exact q11EdgeS000G017082P07AtanH0_exact q11EdgeS000G017082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P07AtanDown = N3.frac (26380469719) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P07AtanUp = N3.frac (3297558715) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G017082P07AtanH0 = N3.frac (8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_944ca6eec1adebca
  have hBridge7 : q11EdgeS000G017082P07AtanP6 = N3.frac (113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_705ecb77bfbbac22
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26380469719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26380469719 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26380469719 : Int) * (8945779517790490695754437272095724066178482285673885705955670536914171431282107312723149783025659513820707871106520049485013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (235993865681922461585501174316406212397201003986597849375030504555404771144912521309801516281409831004351445988870507188905766990821347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanH0) = N3.frac (235993865681922461585501174316406212397201003986597849375030504555404771144912521309801516281409831004351445988870507188905766990821347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26380469719 : Int) * (113603128005202286881985265718560102486204343912621891063710313763243070042959289837532141807741314389653481825026570246577761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2996903878324919803559763228892643559918850309833183779102726632019222744504883574708761096648333664041512644188030292760270987439319159 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanP6) = N3.frac (2996903878324919803559763228892643559918850309833183779102726632019222744504883574708761096648333664041512644188030292760270987439319159) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2996903878324919803559763228892643559918850309833183779102726632019222744504883574708761096648333664041512644188030292760270987439319159 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2996903878324919803559763228892643559918850309833183779102726632019222744504883574708761096648333664041512644188030292760270987439319159 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanP6) / (13 : Rat)) = N3.frac (2996903878324919803559763228892643559918850309833183779102726632019222744504883574708761096648333664041512644188030292760270987439319159) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((235993865681922461585501174316406212397201003986597849375030504555404771144912521309801516281409831004351445988870507188905766990821347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2996903878324919803559763228892643559918850309833183779102726632019222744504883574708761096648333664041512644188030292760270987439319159 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanH0) - ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanP6) / (13 : Rat))) = N3.frac (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((235993865681922461585501174316406212397201003986597849375030504555404771144912521309801516281409831004351445988870507188905766990821347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2996903878324919803559763228892643559918850309833183779102726632019222744504883574708761096648333664041512644188030292760270987439319159 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3708888007416056663475510859901224452009432230492568844661403970124994047181304908403298147441093042224990324590895382544978375002228562807461064954416476893871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanH0) + ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanP6) / (13 : Rat))) = N3.frac (3708888007416056663475510859901224452009432230492568844661403970124994047181304908403298147441093042224990324590895382544978375002228562807461064954416476893871) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3297558715 : Int) * 1099511627776 - (26380469719 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082P07AtanUp - q11EdgeS000G017082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3708888007416056663475510859901224452009432230492568844661403970124994047181304908403298147441093042224990324590895382544978375002228562807461064954416476893871 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanH0) + ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P07AtanUp - q11EdgeS000G017082P07AtanDown)) = N3.frac (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P07AtanSeries.lo = N3.frac (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_862e29b34a5b9efe
  have hBridge52 : q11EdgeS000G017082P07AtanSeries.hi = N3.frac (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b68869097e9196ed
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanH0) - ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanP6) / (13 : Rat))) = q11EdgeS000G017082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanH0) + ((q11EdgeS000G017082P07AtanDown * q11EdgeS000G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P07AtanUp - q11EdgeS000G017082P07AtanDown)) = q11EdgeS000G017082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_43b769a801241091 : q11EdgeS000G017082P07AtanShifted.lo = N3.frac (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95ed1528735db283 : q11EdgeS000G017082P07AtanShifted.hi = N3.frac (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanShifted_exact : atanS q11EdgeS000G017082P07AtanReduced = q11EdgeS000G017082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P07AtanReduced q11EdgeS000G017082P07AtanRatio q11EdgeS000G017082P07AtanIndex q11EdgeS000G017082P07AtanSeries q11EdgeS000G017082P07AtanShifted
    q11EdgeS000G017082P07AtanIndex_exact q11EdgeS000G017082P07AtanRatio_exact q11EdgeS000G017082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P07AtanSeries.lo = N3.frac (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_862e29b34a5b9efe
  have hBridge5 : q11EdgeS000G017082P07AtanSeries.hi = N3.frac (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b68869097e9196ed
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P07AtanSeries.lo) = N3.frac (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P07AtanSeries.hi) = N3.frac (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P07AtanShifted.lo = N3.frac (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43b769a801241091
  have hBridge17 : q11EdgeS000G017082P07AtanShifted.hi = N3.frac (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95ed1528735db283
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P07AtanSeries.lo) = q11EdgeS000G017082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P07AtanSeries.hi) = q11EdgeS000G017082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b78b56c39aa54a2e : q11EdgeS000G017082P07AtanPositive.lo = N3.frac (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cd31cdccff61eda : q11EdgeS000G017082P07AtanPositive.hi = N3.frac (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P07AtanPositive_exact : atanP q11EdgeS000G017082P07AtanMagnitude = q11EdgeS000G017082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P07AtanMagnitude q11EdgeS000G017082P07AtanReduced q11EdgeS000G017082P07AtanShifted q11EdgeS000G017082P07AtanPositive
    q11EdgeS000G017082P07AtanReduced_exact q11EdgeS000G017082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P07AtanMagnitude = N3.frac (4655415093226091081) (111696896875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (111696896875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111696896874999999 rfl
  have hInt7 : (1 : Int) * 111696896875000000 < (4655415093226091081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4543718196351091080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P07AtanShifted.lo = N3.frac (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43b769a801241091
  have hBridge24 : q11EdgeS000G017082P07AtanShifted.hi = N3.frac (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95ed1528735db283
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3708888007556675826924494729963808499225465406735014447997747595615444772427629778378434489799412230637485320431789786657342136330554016871934605766038317871791 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P07AtanShifted.hi) = N3.frac (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3708888007416056663454742316024432757770763071316342824791166337477850083592123012843404933821674199052258610191122430253170692378005512878632387011461995122001 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P07AtanShifted.lo) = N3.frac (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P07AtanPositive.lo = N3.frac (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b78b56c39aa54a2e
  have hBridge46 : q11EdgeS000G017082P07AtanPositive.hi = N3.frac (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cd31cdccff61eda
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P07AtanShifted.hi) = q11EdgeS000G017082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P07AtanShifted.lo) = q11EdgeS000G017082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P07AtanValue_exact : atanI q11EdgeS000G017082P07AtanArgument = q11EdgeS000G017082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P07AtanArgument q11EdgeS000G017082P07AtanMagnitude q11EdgeS000G017082P07AtanPositive q11EdgeS000G017082P07AtanValue
    q11EdgeS000G017082P07AtanMagnitude_exact q11EdgeS000G017082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P07AtanArgument = N3.frac (4655415093226091081) (111696896875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (111696896875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111696896874999999 rfl
  have hInt7 : (0 : Int) * 111696896875000000 ≤ (4655415093226091081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4655415093226091081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P07AtanPositive.lo = N3.frac (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b78b56c39aa54a2e
  have hBridge10 : q11EdgeS000G017082P07AtanPositive.hi = N3.frac (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cd31cdccff61eda
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700733416763 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2520015217527987063353249859455636196937166745722342333046353700497497032282611191935379879255329401967168461376659498110720776721559116941964669505763948480112748749737951232 rfl
  have hInt13 : (4561533170987420357923676696574441376199853973699184871208947082788757653774950931977820995566447421342610379687184491664613017310495117184907109113625395180324505461321780557 : Int) * 1099511627776 < ((1700733416763 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 428982381125647147341632738416347879294806073557854735799143493020309904898360114558958146921077653210065352353859369861483049700629033659779000999504889919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P07AtanPositive.lo) = N3.frac (1700733416763) 1099511627776 := root129_rdn_cert (1700733416763 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700733416765 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2520015234175820746652126896111827808281778472574268786371373054829179720118840824927068226710831021580276018648805143977222850430981620553772701433482176185878453218101428223 rfl
  have hInt17 : (4561533170990102455630334381671960946130561936482144332743186575984767912816755069814898356439061453587385740896570466691250137077095185126935300081722975390078180784062968499 : Int) * 1099511627776 ≤ (1700733416765 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 428982364477813464042755701760156267950194346705928282474124138688627217062130481567269799465576033596957795081713723994980975991206530047970969071786662214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G017082P07AtanPositive.hi) = N3.frac (1700733416765) 1099511627776 := root129_rup_cert (1700733416765 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P07AtanValue.lo = N3.frac (1700733416763) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082P07AtanValue.hi = N3.frac (1700733416765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700733416763 : Int) * 1099511627776 = (1700733416763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P07AtanPositive.lo) = q11EdgeS000G017082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700733416765 : Int) * 1099511627776 = (1700733416765 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P07AtanPositive.hi) = q11EdgeS000G017082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P07 : EV := ⟨⟨((-503510088735 : Rat) / 549755813888), ((-1007020177467 : Rat) / 1099511627776)⟩, ⟨((545097155971 : Rat) / 2199023255552), ((272548577987 : Rat) / 1099511627776)⟩, ⟨((1700733416763 : Rat) / 1099511627776), ((1700733416765 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082P07AtU_exact : edge q11EdgeS000G017082P07U q11EdgeS000G017082Y = q11EdgeS000G017082P07 := by
  refine q11Edge082_exact q11EdgeS000G017082P07U q11EdgeS000G017082Y q11EdgeS000G017082P07LogArgument q11EdgeS000G017082P07AtanArgument q11EdgeS000G017082P07LogValue q11EdgeS000G017082P07AtanValue q11EdgeS000G017082P07
    q11EdgeS000G017082P07LogArgument_exact q11EdgeS000G017082P07AtanArgument_exact q11EdgeS000G017082P07LogValue_exact q11EdgeS000G017082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P07U = N3.frac (200182849008721916483) (156278153224026100625) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (156278153224026100625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156278153224026100624 rfl
  have hInt18 : (0 : Int) * 156278153224026100625 ≤ (200182849008721916483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200182849008721916483 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P07LogValue.lo = N3.frac (545097155971) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082P07LogValue.hi = N3.frac (272548577987) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545097155971 : Int) * (2199023255552 : Int) = (545097155971 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.lo) = N3.frac (545097155971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272548577987 : Int) * (1099511627776 : Int) = (272548577987 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.hi) = N3.frac (272548577987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P07AtanValue.lo = N3.frac (1700733416763) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082P07AtanValue.hi = N3.frac (1700733416765) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545097155971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653926099581 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1653926099581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156278153224026100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200182849008721916483 : Int) * (-1653926099581 : Int) * (343659293274352160581007441920000 : Int) = (-331087638664007691578599423293623 : Int) * 156278153224026100625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.lo) - (1 : Rat))) = N3.frac (-331087638664007691578599423293623) (343659293274352160581007441920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1700733416763 : Int) * (4295741165929402007262593024 : Int) = (204214143443846447864296875 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P07AtanValue.lo) = N3.frac (204214143443846447864296875) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-331087638664007691578599423293623 : Int) * 4295741165929402007262593024 + (204214143443846447864296875 : Int) * 343659293274352160581007441920000) * (343659293274352160581007441920000 : Int) = (-314750507188499975749455673293623 : Int) * 343659293274352160581007441920000 * 4295741165929402007262593024 := rfl
  have hBridge57 : ((q11EdgeS000G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P07AtanValue.lo)) = N3.frac (-314750507188499975749455673293623) (343659293274352160581007441920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272548577987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826963049789 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.hi) - (1 : Rat)) = N3.frac (-826963049789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156278153224026100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171829646637176080290503720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200182849008721916483 : Int) * (-826963049789 : Int) * (171829646637176080290503720960000 : Int) = (-165543819331703571515786628772087 : Int) * 156278153224026100625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.hi) - (1 : Rat))) = N3.frac (-165543819331703571515786628772087) (171829646637176080290503720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1700733416765 : Int) * (4295741165929402007262593024 : Int) = (204214143444086596192578125 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P07AtanValue.hi) = N3.frac (204214143444086596192578125) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171829646637176080290503720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171829646637176080290503720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-165543819331703571515786628772087 : Int) * 4295741165929402007262593024 + (204214143444086596192578125 : Int) * 171829646637176080290503720960000) * (171829646637176080290503720960000 : Int) = (-157375253593940107668083503772087 : Int) * 171829646637176080290503720960000 * 4295741165929402007262593024 := rfl
  have hBridge77 : ((q11EdgeS000G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P07AtanValue.hi)) = N3.frac (-157375253593940107668083503772087) (171829646637176080290503720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343659293274352160581007441920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1007020177470 : Int) * 343659293274352160581007441920000 ≤ (-314750507188499975749455673293623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203692543543519584639641611927552 rfl
  have hInt80 : (-314750507188499975749455673293623 : Int) * 1099511627776 < ((-1007020177470 : Int)+1) * 343659293274352160581007441920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139966749730832575941365829992447 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P07AtanValue.lo))) = N3.frac (-1007020177470) 1099511627776 := root129_rdn_cert (-1007020177470 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171829646637176080290503720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1007020177467 : Int)-1) * 171829646637176080290503720960000 < (-157375253593940107668083503772087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98903868920481321512737846591487 rfl
  have hInt84 : (-157375253593940107668083503772087 : Int) * 1099511627776 ≤ (-1007020177467 : Int) * 171829646637176080290503720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72925777716694758777765874368512 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P07AtanValue.hi))) = N3.frac (-1007020177467) 1099511627776 := root129_rup_cert (-1007020177467 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P07.g.lo = N3.frac (-503510088735) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1007020177470 : Int) * 549755813888 = (-503510088735 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P07AtanValue.lo))) = q11EdgeS000G017082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P07.g.hi = N3.frac (-1007020177467) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1007020177467 : Int) * 1099511627776 = (-1007020177467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P07AtanValue.hi))) = q11EdgeS000G017082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P07.l.lo = N3.frac (545097155971) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545097155971 : Int) * 2199023255552 = (545097155971 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.lo) = q11EdgeS000G017082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P07.l.hi = N3.frac (272548577987) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272548577987 : Int) * 1099511627776 = (272548577987 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P07LogValue.hi) = q11EdgeS000G017082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P07.a.lo = N3.frac (1700733416763) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700733416763 : Int) * 1099511627776 = (1700733416763 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082P07AtanValue.lo = q11EdgeS000G017082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P07.a.hi = N3.frac (1700733416765) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700733416765 : Int) * 1099511627776 = (1700733416765 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082P07AtanValue.hi = q11EdgeS000G017082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P07_exact : edge (q11EdgeS000G017082X - pinnedEdge 7) q11EdgeS000G017082Y = q11EdgeS000G017082P07 := by
  rw [q11EdgeS000G017082P07U_exact]
  exact q11EdgeS000G017082P07AtU_exact

end Li2Lean.P0.Q11Data
end
