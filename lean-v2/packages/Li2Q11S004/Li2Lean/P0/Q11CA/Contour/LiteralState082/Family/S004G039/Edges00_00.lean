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
def q11EdgeS004G039082P00U : Rat := ((9912108427628383801311 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082P00LogArgument : Rat := ((155243876423015560453747479697344062325318721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082P00AtanArgument : Rat := ((9912108427628383801311 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082P00U_exact : q11EdgeS004G039082X - pinnedEdge 0 = q11EdgeS004G039082P00U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (8 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (9912108427628383801311 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 0) = N3.frac (9912108427628383801311) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P00U = N3.frac (9912108427628383801311) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9912108427628383801311 : Int) * 7173642109874103445000 = (9912108427628383801311 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 0) = q11EdgeS004G039082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P00LogArgument_exact : q11EdgeS004G039082P00U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P00LogArgument := by
  have hBridge1 : q11EdgeS004G039082P00U = N3.frac (9912108427628383801311) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9912108427628383801311 : Int) * (9912108427628383801311 : Int) * (51461141120558978443111987842560868025000000 : Int) = (98249893481061631074124979697344062325318721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082P00U * q11EdgeS004G039082P00U) = N3.frac (98249893481061631074124979697344062325318721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00U ^ 2) = (q11EdgeS004G039082P00U * q11EdgeS004G039082P00U) := pow_two q11EdgeS004G039082P00U
  have hBridge8 : (q11EdgeS004G039082P00U ^ 2) = N3.frac (98249893481061631074124979697344062325318721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((98249893481061631074124979697344062325318721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (155243876423015560453747479697344062325318721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P00U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (155243876423015560453747479697344062325318721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P00LogArgument = N3.frac (155243876423015560453747479697344062325318721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155243876423015560453747479697344062325318721 : Int) * 51461141120558978443111987842560868025000000 = (155243876423015560453747479697344062325318721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082P00U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P00AtanArgument_exact : q11EdgeS004G039082P00U / q11EdgeS004G039082Y = q11EdgeS004G039082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P00U = N3.frac (9912108427628383801311) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9912108427628383801311 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (9912108427628383801311 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P00U / q11EdgeS004G039082Y) = N3.frac (9912108427628383801311) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P00AtanArgument = N3.frac (9912108427628383801311) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9912108427628383801311 : Int) * 7549435935350000000000 = (9912108427628383801311 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P00U / q11EdgeS004G039082Y) = q11EdgeS004G039082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P00LogK : Int := 2
def q11EdgeS004G039082P00LogDown : Rat := ((207307450281 : Rat) / 274877906944)
def q11EdgeS004G039082P00LogUp : Rat := ((829229801125 : Rat) / 1099511627776)
def q11EdgeS004G039082P00LogY : Rat := ((-67570456663 : Rat) / 482185357225)
theorem q11EdgeS004G039082P00LogK_exact : logRed q11EdgeS004G039082P00LogArgument = q11EdgeS004G039082P00LogK := by
  have hBridge1 : q11EdgeS004G039082P00LogArgument = N3.frac (155243876423015560453747479697344062325318721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-16614570668746798577945739078201130729368319 : Int) * 155243876423015560453747479697344062325318721 + (50121514983077976304273810459332003688937627 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P00LogArgument.num = (155243876423015560453747479697344062325318721 : Int) ∧ q11EdgeS004G039082P00LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (-16614570668746798577945739078201130729368319) (50121514983077976304273810459332003688937627) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 155243876423015560453747479697344062325318721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (155243876423015560453747479697344062325318721 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 155243876423015560453747479697344062325318721 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155243876423015560453747479697344062325318721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (155243876423015560453747479697344062325318721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P00LogArgument / pow2z (1 : Int)) = N3.frac (155243876423015560453747479697344062325318721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (102922282241117956886223975685121736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102922282241117956886223975685121736049999999 rfl
  have hInt41 : (4 : Int) * 102922282241117956886223975685121736050000000 < (155243876423015560453747479697344062325318721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54042500304574853816346536351545242775956162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G039082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 145 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 155243876423015560453747479697344062325318721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G039082P00LogArgument (1) he hBridge42
theorem q11EdgeS004G039082P00LogDown_exact : rdn (q11EdgeS004G039082P00LogArgument / pow2z q11EdgeS004G039082P00LogK) = q11EdgeS004G039082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogArgument = N3.frac (155243876423015560453747479697344062325318721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205844564482235913772447951370243472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155243876423015560453747479697344062325318721 : Int) * 1 * (205844564482235913772447951370243472100000000 : Int) = (155243876423015560453747479697344062325318721 : Int) * 51461141120558978443111987842560868025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P00LogArgument / pow2z q11EdgeS004G039082P00LogK) = N3.frac (155243876423015560453747479697344062325318721) (205844564482235913772447951370243472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205844564482235913772447951370243472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (829229801124 : Int) * 205844564482235913772447951370243472100000000 ≤ (155243876423015560453747479697344062325318721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65146416699397255896064130297339944316394496 rfl
  have hInt18 : (155243876423015560453747479697344062325318721 : Int) * 1099511627776 < ((829229801124 : Int)+1) * 205844564482235913772447951370243472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140698147782838657876383821072903527783605503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P00LogArgument / pow2z q11EdgeS004G039082P00LogK)) = N3.frac (829229801124) 1099511627776 := root129_rdn_cert (829229801124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P00LogDown = N3.frac (207307450281) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (829229801124 : Int) * 274877906944 = (207307450281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P00LogArgument / pow2z q11EdgeS004G039082P00LogK)) = q11EdgeS004G039082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P00LogUp_exact : rup (q11EdgeS004G039082P00LogArgument / pow2z q11EdgeS004G039082P00LogK) = q11EdgeS004G039082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G039082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogArgument = N3.frac (155243876423015560453747479697344062325318721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205844564482235913772447951370243472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155243876423015560453747479697344062325318721 : Int) * 1 * (205844564482235913772447951370243472100000000 : Int) = (155243876423015560453747479697344062325318721 : Int) * 51461141120558978443111987842560868025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P00LogArgument / pow2z q11EdgeS004G039082P00LogK) = N3.frac (155243876423015560453747479697344062325318721) (205844564482235913772447951370243472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205844564482235913772447951370243472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((829229801125 : Int)-1) * 205844564482235913772447951370243472100000000 < (155243876423015560453747479697344062325318721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65146416699397255896064130297339944316394495 rfl
  have hInt18 : (155243876423015560453747479697344062325318721 : Int) * 1099511627776 ≤ (829229801125 : Int) * 205844564482235913772447951370243472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140698147782838657876383821072903527783605504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P00LogArgument / pow2z q11EdgeS004G039082P00LogK)) = N3.frac (829229801125) 1099511627776 := root129_rup_cert (829229801125 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P00LogUp = N3.frac (829229801125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (829229801125 : Int) * 1099511627776 = (829229801125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P00LogArgument / pow2z q11EdgeS004G039082P00LogK)) = q11EdgeS004G039082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P00LogY_exact : logCoordinate q11EdgeS004G039082P00LogDown = q11EdgeS004G039082P00LogY := by
  have hBridge1 : q11EdgeS004G039082P00LogDown = N3.frac (207307450281) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((207307450281 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-67570456663 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P00LogDown - (1 : Rat)) = N3.frac (-67570456663) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((207307450281 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (482185357225 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P00LogDown + (1 : Rat)) = N3.frac (482185357225) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-67570456663 : Int) * 274877906944 * (482185357225 : Int) = (-67570456663 : Int) * 274877906944 * (482185357225 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P00LogDown - (1 : Rat)) / (q11EdgeS004G039082P00LogDown + (1 : Rat))) = N3.frac (-67570456663) (482185357225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P00LogDown = ((q11EdgeS004G039082P00LogDown - (1 : Rat)) / (q11EdgeS004G039082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P00LogDown = N3.frac (-67570456663) (482185357225) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt23 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-67570456663 : Int) * 482185357225 = (-67570456663 : Int) * 482185357225 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P00LogDown = q11EdgeS004G039082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P00LogH0 : Rat := ((473958934900301943839954411902654110133957442802230986685313933254016851499149704956251186101489705618960555906924055612 : Rat) / 470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125)
def q11EdgeS004G039082P00LogH1 : Rat := ((683098473206585213414202195610289068011436917404701682960967116524107583133477682527381859327623 : Rat) / 2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125)
def q11EdgeS004G039082P00LogH2 : Rat := ((1766810521987672130829435387514319990730092429462350866725341945177076192 : Rat) / 8709983682201971921835201764002610973369599295498309835617239348876953125)
def q11EdgeS004G039082P00LogH3 : Rat := ((5434746811874533622582184584154224895248114356943 : Rat) / 37461857349757891165202961269426531769085395703125)
def q11EdgeS004G039082P00LogH4 : Rat := ((2598621805467026706566996 : Rat) / 23017769153497885110361875)
def q11EdgeS004G039082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P00LogP1 : Rat := ((4565766613646361095569 : Rat) / 232502718722200859700625)
def q11EdgeS004G039082P00LogP2 : Rat := ((20846224770287759589599867541459157951433761 : Rat) / 54057514213214850166238039349821835164625390625)
def q11EdgeS004G039082P00LogP3 : Rat := ((95178997076747635817766478897740872880184565317178436454294105009 : Rat) / 12568519021936467419675615821071588706161037944442005534801211181640625)
def q11EdgeS004G039082P00LogP4 : Rat := ((434565087173358955069126391844376485056771147716997516635893619295268250025155570605121 : Rat) / 2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625)
def q11EdgeS004G039082P00LogP5 : Rat := ((1984122766472442825960594670588387228034762287260954390260143212414096867880817898183826635051162341841808849 : Rat) / 679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625)
def q11EdgeS004G039082P00LogP6 : Rat := ((9059041484535535004402776087033795837380987885128936756376009035723937159608925155483685890886614646412655797931905693928318890081 : Rat) / 157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625)
theorem q11EdgeS004G039082P00LogH6_exact : hsum (q11EdgeS004G039082P00LogY ^ 2) 6 0 = q11EdgeS004G039082P00LogH6 := by
  have hBridge1 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt2 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge6 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge8 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P00LogH5_exact : hsum (q11EdgeS004G039082P00LogY ^ 2) 5 1 = q11EdgeS004G039082P00LogH5 := by
  have hBridge1 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt2 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge6 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge8 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565766613646361095569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 232502718722200859700625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH6)) = q11EdgeS004G039082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 5 0 q11EdgeS004G039082P00LogH6 q11EdgeS004G039082P00LogH5 q11EdgeS004G039082P00LogH6_exact hBridge32
theorem q11EdgeS004G039082P00LogH4_exact : hsum (q11EdgeS004G039082P00LogY ^ 2) 4 2 = q11EdgeS004G039082P00LogH4 := by
  have hBridge1 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt2 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge6 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge8 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogH4 = N3.frac (2598621805467026706566996) (23017769153497885110361875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2557529905944209456706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565766613646361095569 : Int) * (1 : Int) * (2557529905944209456706875 : Int) = (4565766613646361095569 : Int) * 232502718722200859700625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH5) = N3.frac (4565766613646361095569) (2557529905944209456706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2557529905944209456706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23017769153497885110361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2557529905944209456706875 + (4565766613646361095569 : Int) * 9) * (23017769153497885110361875 : Int) = (2598621805467026706566996 : Int) * 9 * 2557529905944209456706875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH5)) = N3.frac (2598621805467026706566996) (23017769153497885110361875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23017769153497885110361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23017769153497885110361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2598621805467026706566996 : Int) * 23017769153497885110361875 = (2598621805467026706566996 : Int) * 23017769153497885110361875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH5)) = q11EdgeS004G039082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 4 1 q11EdgeS004G039082P00LogH5 q11EdgeS004G039082P00LogH4 q11EdgeS004G039082P00LogH5_exact hBridge32
theorem q11EdgeS004G039082P00LogH3_exact : hsum (q11EdgeS004G039082P00LogY ^ 2) 3 3 = q11EdgeS004G039082P00LogH3 := by
  have hBridge1 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt2 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge6 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge8 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogH3 = N3.frac (5434746811874533622582184584154224895248114356943) (37461857349757891165202961269426531769085395703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P00LogH4 = N3.frac (2598621805467026706566996) (23017769153497885110361875) := rfl
  have hInt19 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23017769153497885110361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5351693907108270166457565895632361681297913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565766613646361095569 : Int) * (2598621805467026706566996 : Int) * (5351693907108270166457565895632361681297913671875 : Int) = (11864700680894779446374098360266173421457240724 : Int) * 232502718722200859700625 * 23017769153497885110361875 := rfl
  have hBridge23 : ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH4) = N3.frac (11864700680894779446374098360266173421457240724) (5351693907108270166457565895632361681297913671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5351693907108270166457565895632361681297913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37461857349757891165202961269426531769085395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5351693907108270166457565895632361681297913671875 + (11864700680894779446374098360266173421457240724 : Int) * 7) * (37461857349757891165202961269426531769085395703125 : Int) = (5434746811874533622582184584154224895248114356943 : Int) * 7 * 5351693907108270166457565895632361681297913671875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH4)) = N3.frac (5434746811874533622582184584154224895248114356943) (37461857349757891165202961269426531769085395703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37461857349757891165202961269426531769085395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37461857349757891165202961269426531769085395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5434746811874533622582184584154224895248114356943 : Int) * 37461857349757891165202961269426531769085395703125 = (5434746811874533622582184584154224895248114356943 : Int) * 37461857349757891165202961269426531769085395703125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH4)) = q11EdgeS004G039082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 3 2 q11EdgeS004G039082P00LogH4 q11EdgeS004G039082P00LogH3 q11EdgeS004G039082P00LogH4_exact hBridge32
theorem q11EdgeS004G039082P00LogH2_exact : hsum (q11EdgeS004G039082P00LogY ^ 2) 2 4 = q11EdgeS004G039082P00LogH2 := by
  have hBridge1 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt2 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge6 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge8 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogH2 = N3.frac (1766810521987672130829435387514319990730092429462350866725341945177076192) (8709983682201971921835201764002610973369599295498309835617239348876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P00LogH3 = N3.frac (5434746811874533622582184584154224895248114356943) (37461857349757891165202961269426531769085395703125) := rfl
  have hInt19 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37461857349757891165202961269426531769085395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8709983682201971921835201764002610973369599295498309835617239348876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565766613646361095569 : Int) * (5434746811874533622582184584154224895248114356943 : Int) * (8709983682201971921835201764002610973369599295498309835617239348876953125 : Int) = (24813785547277746462395034713797796056172570362688899601894075401685567 : Int) * 232502718722200859700625 * 37461857349757891165202961269426531769085395703125 := rfl
  have hBridge23 : ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH3) = N3.frac (24813785547277746462395034713797796056172570362688899601894075401685567) (8709983682201971921835201764002610973369599295498309835617239348876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8709983682201971921835201764002610973369599295498309835617239348876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8709983682201971921835201764002610973369599295498309835617239348876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8709983682201971921835201764002610973369599295498309835617239348876953125 + (24813785547277746462395034713797796056172570362688899601894075401685567 : Int) * 5) * (8709983682201971921835201764002610973369599295498309835617239348876953125 : Int) = (1766810521987672130829435387514319990730092429462350866725341945177076192 : Int) * 5 * 8709983682201971921835201764002610973369599295498309835617239348876953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH3)) = N3.frac (1766810521987672130829435387514319990730092429462350866725341945177076192) (8709983682201971921835201764002610973369599295498309835617239348876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8709983682201971921835201764002610973369599295498309835617239348876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8709983682201971921835201764002610973369599295498309835617239348876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1766810521987672130829435387514319990730092429462350866725341945177076192 : Int) * 8709983682201971921835201764002610973369599295498309835617239348876953125 = (1766810521987672130829435387514319990730092429462350866725341945177076192 : Int) * 8709983682201971921835201764002610973369599295498309835617239348876953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH3)) = q11EdgeS004G039082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 2 3 q11EdgeS004G039082P00LogH3 q11EdgeS004G039082P00LogH2 q11EdgeS004G039082P00LogH3_exact hBridge32
theorem q11EdgeS004G039082P00LogH1_exact : hsum (q11EdgeS004G039082P00LogY ^ 2) 1 5 = q11EdgeS004G039082P00LogH1 := by
  have hBridge1 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt2 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge6 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge8 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogH1 = N3.frac (683098473206585213414202195610289068011436917404701682960967116524107583133477682527381859327623) (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P00LogH2 = N3.frac (1766810521987672130829435387514319990730092429462350866725341945177076192) (8709983682201971921835201764002610973369599295498309835617239348876953125) := rfl
  have hInt19 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8709983682201971921835201764002610973369599295498309835617239348876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565766613646361095569 : Int) * (1766810521987672130829435387514319990730092429462350866725341945177076192 : Int) * (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 : Int) = (8066844493930413397186392611948481830821379441727599594670096854152839577491582199165306593248 : Int) * 232502718722200859700625 * 8709983682201971921835201764002610973369599295498309835617239348876953125 := rfl
  have hBridge23 : ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH2) = N3.frac (8066844493930413397186392611948481830821379441727599594670096854152839577491582199165306593248) (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 + (8066844493930413397186392611948481830821379441727599594670096854152839577491582199165306593248 : Int) * 3) * (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 : Int) = (683098473206585213414202195610289068011436917404701682960967116524107583133477682527381859327623 : Int) * 3 * 2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH2)) = N3.frac (683098473206585213414202195610289068011436917404701682960967116524107583133477682527381859327623) (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (683098473206585213414202195610289068011436917404701682960967116524107583133477682527381859327623 : Int) * 2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 = (683098473206585213414202195610289068011436917404701682960967116524107583133477682527381859327623 : Int) * 2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH2)) = q11EdgeS004G039082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 1 4 q11EdgeS004G039082P00LogH2 q11EdgeS004G039082P00LogH1 q11EdgeS004G039082P00LogH2_exact hBridge32
theorem q11EdgeS004G039082P00LogH0_exact : hsum (q11EdgeS004G039082P00LogY ^ 2) 0 6 = q11EdgeS004G039082P00LogH0 := by
  have hBridge1 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt2 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge6 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge8 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P00LogH0 = N3.frac (473958934900301943839954411902654110133957442802230986685313933254016851499149704956251186101489705618960555906924055612) (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P00LogH1 = N3.frac (683098473206585213414202195610289068011436917404701682960967116524107583133477682527381859327623) (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125) := rfl
  have hInt19 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4565766613646361095569 : Int) * (683098473206585213414202195610289068011436917404701682960967116524107583133477682527381859327623 : Int) * (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 : Int) = (3118868202799430096669363735756512392144256664210681871443729786766919817991259386098308932459333429487117643984602487 : Int) * 232502718722200859700625 * 2025094886137964400051047408995021758541846613888922250098891059009864230667958300984649658203125 := rfl
  have hBridge23 : ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH1) = N3.frac (3118868202799430096669363735756512392144256664210681871443729786766919817991259386098308932459333429487117643984602487) (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 + (3118868202799430096669363735756512392144256664210681871443729786766919817991259386098308932459333429487117643984602487 : Int) * 1) * (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 : Int) = (473958934900301943839954411902654110133957442802230986685313933254016851499149704956251186101489705618960555906924055612 : Int) * 1 * 470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH1)) = N3.frac (473958934900301943839954411902654110133957442802230986685313933254016851499149704956251186101489705618960555906924055612) (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (473958934900301943839954411902654110133957442802230986685313933254016851499149704956251186101489705618960555906924055612 : Int) * 470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 = (473958934900301943839954411902654110133957442802230986685313933254016851499149704956251186101489705618960555906924055612 : Int) * 470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P00LogY ^ 2) * q11EdgeS004G039082P00LogH1)) = q11EdgeS004G039082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 0 5 q11EdgeS004G039082P00LogH1 q11EdgeS004G039082P00LogH0 q11EdgeS004G039082P00LogH1_exact hBridge32
theorem q11EdgeS004G039082P00LogP0_exact : (q11EdgeS004G039082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P00LogP0 := by
  have hBridge1 : q11EdgeS004G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P00LogP1_exact : (q11EdgeS004G039082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P00LogP1 := by
  have hBridge1 : q11EdgeS004G039082P00LogP1 = N3.frac (4565766613646361095569) (232502718722200859700625) := rfl
  have hBridge2 : q11EdgeS004G039082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt4 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge8 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge10 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4565766613646361095569 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 1 * 232502718722200859700625 := rfl
  have hBridge15 : (q11EdgeS004G039082P00LogP0 * (q11EdgeS004G039082P00LogY ^ 2)) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4565766613646361095569 : Int) * 232502718722200859700625 = (4565766613646361095569 : Int) * 232502718722200859700625 := rfl
  have hBridge19 : (q11EdgeS004G039082P00LogP0 * (q11EdgeS004G039082P00LogY ^ 2)) = q11EdgeS004G039082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 0 q11EdgeS004G039082P00LogP0 q11EdgeS004G039082P00LogP1 q11EdgeS004G039082P00LogP0_exact hBridge19
theorem q11EdgeS004G039082P00LogP2_exact : (q11EdgeS004G039082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P00LogP2 := by
  have hBridge1 : q11EdgeS004G039082P00LogP2 = N3.frac (20846224770287759589599867541459157951433761) (54057514213214850166238039349821835164625390625) := rfl
  have hBridge2 : q11EdgeS004G039082P00LogP1 = N3.frac (4565766613646361095569) (232502718722200859700625) := rfl
  have hBridge3 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt4 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge8 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge10 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge9.trans hBridge8
  have hInt11 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54057514213214850166238039349821835164625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4565766613646361095569 : Int) * (4565766613646361095569 : Int) * (54057514213214850166238039349821835164625390625 : Int) = (20846224770287759589599867541459157951433761 : Int) * 232502718722200859700625 * 232502718722200859700625 := rfl
  have hBridge15 : (q11EdgeS004G039082P00LogP1 * (q11EdgeS004G039082P00LogY ^ 2)) = N3.frac (20846224770287759589599867541459157951433761) (54057514213214850166238039349821835164625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54057514213214850166238039349821835164625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54057514213214850166238039349821835164625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20846224770287759589599867541459157951433761 : Int) * 54057514213214850166238039349821835164625390625 = (20846224770287759589599867541459157951433761 : Int) * 54057514213214850166238039349821835164625390625 := rfl
  have hBridge19 : (q11EdgeS004G039082P00LogP1 * (q11EdgeS004G039082P00LogY ^ 2)) = q11EdgeS004G039082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 1 q11EdgeS004G039082P00LogP1 q11EdgeS004G039082P00LogP2 q11EdgeS004G039082P00LogP1_exact hBridge19
theorem q11EdgeS004G039082P00LogP3_exact : (q11EdgeS004G039082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P00LogP3 := by
  have hBridge1 : q11EdgeS004G039082P00LogP3 = N3.frac (95178997076747635817766478897740872880184565317178436454294105009) (12568519021936467419675615821071588706161037944442005534801211181640625) := rfl
  have hBridge2 : q11EdgeS004G039082P00LogP2 = N3.frac (20846224770287759589599867541459157951433761) (54057514213214850166238039349821835164625390625) := rfl
  have hBridge3 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt4 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge8 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge10 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge9.trans hBridge8
  have hInt11 : (54057514213214850166238039349821835164625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12568519021936467419675615821071588706161037944442005534801211181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20846224770287759589599867541459157951433761 : Int) * (4565766613646361095569 : Int) * (12568519021936467419675615821071588706161037944442005534801211181640625 : Int) = (95178997076747635817766478897740872880184565317178436454294105009 : Int) * 54057514213214850166238039349821835164625390625 * 232502718722200859700625 := rfl
  have hBridge15 : (q11EdgeS004G039082P00LogP2 * (q11EdgeS004G039082P00LogY ^ 2)) = N3.frac (95178997076747635817766478897740872880184565317178436454294105009) (12568519021936467419675615821071588706161037944442005534801211181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12568519021936467419675615821071588706161037944442005534801211181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12568519021936467419675615821071588706161037944442005534801211181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95178997076747635817766478897740872880184565317178436454294105009 : Int) * 12568519021936467419675615821071588706161037944442005534801211181640625 = (95178997076747635817766478897740872880184565317178436454294105009 : Int) * 12568519021936467419675615821071588706161037944442005534801211181640625 := rfl
  have hBridge19 : (q11EdgeS004G039082P00LogP2 * (q11EdgeS004G039082P00LogY ^ 2)) = q11EdgeS004G039082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 2 q11EdgeS004G039082P00LogP2 q11EdgeS004G039082P00LogP3 q11EdgeS004G039082P00LogP2_exact hBridge19
theorem q11EdgeS004G039082P00LogP4_exact : (q11EdgeS004G039082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P00LogP4 := by
  have hBridge1 : q11EdgeS004G039082P00LogP4 = N3.frac (434565087173358955069126391844376485056771147716997516635893619295268250025155570605121) (2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625) := rfl
  have hBridge2 : q11EdgeS004G039082P00LogP3 = N3.frac (95178997076747635817766478897740872880184565317178436454294105009) (12568519021936467419675615821071588706161037944442005534801211181640625) := rfl
  have hBridge3 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt4 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge8 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge10 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge9.trans hBridge8
  have hInt11 : (12568519021936467419675615821071588706161037944442005534801211181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95178997076747635817766478897740872880184565317178436454294105009 : Int) * (4565766613646361095569 : Int) * (2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625 : Int) = (434565087173358955069126391844376485056771147716997516635893619295268250025155570605121 : Int) * 12568519021936467419675615821071588706161037944442005534801211181640625 * 232502718722200859700625 := rfl
  have hBridge15 : (q11EdgeS004G039082P00LogP3 * (q11EdgeS004G039082P00LogY ^ 2)) = N3.frac (434565087173358955069126391844376485056771147716997516635893619295268250025155570605121) (2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (434565087173358955069126391844376485056771147716997516635893619295268250025155570605121 : Int) * 2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625 = (434565087173358955069126391844376485056771147716997516635893619295268250025155570605121 : Int) * 2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625 := rfl
  have hBridge19 : (q11EdgeS004G039082P00LogP3 * (q11EdgeS004G039082P00LogY ^ 2)) = q11EdgeS004G039082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 3 q11EdgeS004G039082P00LogP3 q11EdgeS004G039082P00LogP4 q11EdgeS004G039082P00LogP3_exact hBridge19
theorem q11EdgeS004G039082P00LogP5_exact : (q11EdgeS004G039082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P00LogP5 := by
  have hBridge1 : q11EdgeS004G039082P00LogP5 = N3.frac (1984122766472442825960594670588387228034762287260954390260143212414096867880817898183826635051162341841808849) (679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625) := rfl
  have hBridge2 : q11EdgeS004G039082P00LogP4 = N3.frac (434565087173358955069126391844376485056771147716997516635893619295268250025155570605121) (2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625) := rfl
  have hBridge3 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt4 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge8 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge10 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge9.trans hBridge8
  have hInt11 : (2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (434565087173358955069126391844376485056771147716997516635893619295268250025155570605121 : Int) * (4565766613646361095569 : Int) * (679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625 : Int) = (1984122766472442825960594670588387228034762287260954390260143212414096867880817898183826635051162341841808849 : Int) * 2922214842911925541199202610382426780002664666506381313274013072164306249160112988433837890625 * 232502718722200859700625 := rfl
  have hBridge15 : (q11EdgeS004G039082P00LogP4 * (q11EdgeS004G039082P00LogY ^ 2)) = N3.frac (1984122766472442825960594670588387228034762287260954390260143212414096867880817898183826635051162341841808849) (679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1984122766472442825960594670588387228034762287260954390260143212414096867880817898183826635051162341841808849 : Int) * 679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625 = (1984122766472442825960594670588387228034762287260954390260143212414096867880817898183826635051162341841808849 : Int) * 679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625 := rfl
  have hBridge19 : (q11EdgeS004G039082P00LogP4 * (q11EdgeS004G039082P00LogY ^ 2)) = q11EdgeS004G039082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 4 q11EdgeS004G039082P00LogP4 q11EdgeS004G039082P00LogP5 q11EdgeS004G039082P00LogP4_exact hBridge19
theorem q11EdgeS004G039082P00LogP6_exact : (q11EdgeS004G039082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P00LogP6 := by
  have hBridge1 : q11EdgeS004G039082P00LogP6 = N3.frac (9059041484535535004402776087033795837380987885128936756376009035723937159608925155483685890886614646412655797931905693928318890081) (157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625) := rfl
  have hBridge2 : q11EdgeS004G039082P00LogP5 = N3.frac (1984122766472442825960594670588387228034762287260954390260143212414096867880817898183826635051162341841808849) (679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625) := rfl
  have hBridge3 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hInt4 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge8 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge10 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge9.trans hBridge8
  have hInt11 : (679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1984122766472442825960594670588387228034762287260954390260143212414096867880817898183826635051162341841808849 : Int) * (4565766613646361095569 : Int) * (157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625 : Int) = (9059041484535535004402776087033795837380987885128936756376009035723937159608925155483685890886614646412655797931905693928318890081 : Int) * 679422895667391794723355047859881093422529850127013426859841563444805096221007857965588567343478170547580718994140625 * 232502718722200859700625 := rfl
  have hBridge15 : (q11EdgeS004G039082P00LogP5 * (q11EdgeS004G039082P00LogY ^ 2)) = N3.frac (9059041484535535004402776087033795837380987885128936756376009035723937159608925155483685890886614646412655797931905693928318890081) (157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9059041484535535004402776087033795837380987885128936756376009035723937159608925155483685890886614646412655797931905693928318890081 : Int) * 157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625 = (9059041484535535004402776087033795837380987885128936756376009035723937159608925155483685890886614646412655797931905693928318890081 : Int) * 157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625 := rfl
  have hBridge19 : (q11EdgeS004G039082P00LogP5 * (q11EdgeS004G039082P00LogY ^ 2)) = q11EdgeS004G039082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00LogY ^ 2) 5 q11EdgeS004G039082P00LogP5 q11EdgeS004G039082P00LogP6 q11EdgeS004G039082P00LogP5_exact hBridge19
def q11EdgeS004G039082P00LogPositive : QI := ⟨((1214048078593 : Rat) / 1099511627776), ((1214048078631 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082P00LogPositive_exact : logPos q11EdgeS004G039082P00LogArgument q11EdgeS004G039082P00LogK = q11EdgeS004G039082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P00LogArgument q11EdgeS004G039082P00LogK q11EdgeS004G039082P00LogDown q11EdgeS004G039082P00LogUp q11EdgeS004G039082P00LogY q11EdgeS004G039082P00LogH0 q11EdgeS004G039082P00LogP6 q11EdgeS004G039082P00LogPositive
    q11EdgeS004G039082P00LogDown_exact q11EdgeS004G039082P00LogUp_exact q11EdgeS004G039082P00LogY_exact q11EdgeS004G039082P00LogH0_exact q11EdgeS004G039082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P00LogDown = N3.frac (207307450281) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G039082P00LogUp = N3.frac (829229801125) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P00LogY = N3.frac (-67570456663) (482185357225) := rfl
  have hBridge7 : q11EdgeS004G039082P00LogH0 = N3.frac (473958934900301943839954411902654110133957442802230986685313933254016851499149704956251186101489705618960555906924055612) (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125) := rfl
  have hBridge8 : q11EdgeS004G039082P00LogP6 = N3.frac (9059041484535535004402776087033795837380987885128936756376009035723937159608925155483685890886614646412655797931905693928318890081) (157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (207307450281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207307450280 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (482185357225 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482185357224 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-67570456663 : Int) * 1 < (0 : Int) * 482185357225 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67570456662 rfl
  have hBridge16 : q11EdgeS004G039082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082P00LogY) = N3.frac (67570456663) (482185357225) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-67570456663) (482185357225))
  have hInt18 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-67570456663 : Int) * (473958934900301943839954411902654110133957442802230986685313933254016851499149704956251186101489705618960555906924055612 : Int) * (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 : Int) = (-32025621670722490721852299397363940923485400513554450165535735145490620234895001720095607081413058073266601834015200561362847942756 : Int) * 482185357225 * 470840066697502513743285048166897597741813186138020304813870203467249931681158445570152877169030372189473438262939453125 := rfl
  have hBridge22 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0) = N3.frac (-32025621670722490721852299397363940923485400513554450165535735145490620234895001720095607081413058073266601834015200561362847942756) (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32025621670722490721852299397363940923485400513554450165535735145490620234895001720095607081413058073266601834015200561362847942756 : Int) * (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 : Int) = (-64051243341444981443704598794727881846970801027108900331071470290981240469790003440191214162826116146533203668030401122725695885512 : Int) * 1 * 227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) = N3.frac (-64051243341444981443704598794727881846970801027108900331071470290981240469790003440191214162826116146533203668030401122725695885512) (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76169697584129333544959377618215483724953715988358366599014336879336704296331891604490876107820959468811451372143237857460248944267584383487701416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67570456663 : Int) * (9059041484535535004402776087033795837380987885128936756376009035723937159608925155483685890886614646412655797931905693928318890081 : Int) * (76169697584129333544959377618215483724953715988358366599014336879336704296331891604490876107820959468811451372143237857460248944267584383487701416015625 : Int) = (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703 : Int) * 482185357225 * 157967670404778815595356505422167496481992980305102765761437700778236659769053590643263391785426400489159838302767610256023466587066650390625 := rfl
  have hBridge32 : ((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) = N3.frac (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703) (76169697584129333544959377618215483724953715988358366599014336879336704296331891604490876107820959468811451372143237857460248944267584383487701416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (482185357225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-67570456663 : Int) * (-67570456663 : Int) * (232502718722200859700625 : Int) = (4565766613646361095569 : Int) * 482185357225 * 482185357225 := rfl
  have hBridge37 : (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) = N3.frac (4565766613646361095569) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082P00LogY ^ 2) = (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogY) := pow_two q11EdgeS004G039082P00LogY
  have hBridge39 : (q11EdgeS004G039082P00LogY ^ 2) = N3.frac (4565766613646361095569) (232502718722200859700625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 232502718722200859700625 - (4565766613646361095569 : Int) * 1) * (232502718722200859700625 : Int) = (227936952108554498605056 : Int) * 1 * 232502718722200859700625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2)) = N3.frac (227936952108554498605056) (232502718722200859700625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (76169697584129333544959377618215483724953715988358366599014336879336704296331891604490876107820959468811451372143237857460248944267584383487701416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (232502718722200859700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (74673916957939391349121313234259796341906427980654541002035985084777080704987886278268029870394983695629298533841140553455000616960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227936952108554498605056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703 : Int) * 232502718722200859700625 * (74673916957939391349121313234259796341906427980654541002035985084777080704987886278268029870394983695629298533841140553455000616960000000000000000000000 : Int) = (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703 : Int) * 76169697584129333544959377618215483724953715988358366599014336879336704296331891604490876107820959468811451372143237857460248944267584383487701416015625 * (227936952108554498605056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))) = N3.frac (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703) (74673916957939391349121313234259796341906427980654541002035985084777080704987886278268029870394983695629298533841140553455000616960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (74673916957939391349121313234259796341906427980654541002035985084777080704987886278268029870394983695629298533841140553455000616960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703 : Int) * (37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000 : Int) = (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703 : Int) * 1 * 74673916957939391349121313234259796341906427980654541002035985084777080704987886278268029870394983695629298533841140553455000616960000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2)))) = N3.frac (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703) (37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G039082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G039082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G039082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((829229801125 : Int) * 274877906944 - (207307450281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G039082P00LogUp - q11EdgeS004G039082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (829229801124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (207307450281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (829229801124 : Int) = (1 : Int) * 1099511627776 * (207307450281 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082P00LogUp - q11EdgeS004G039082P00LogDown) / q11EdgeS004G039082P00LogDown) = N3.frac (1) (829229801124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-64051243341444981443704598794727881846970801027108900331071470290981240469790003440191214162826116146533203668030401122725695885512 : Int) * 37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000 - (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703 : Int) * 227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125) * (1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 : Int) = (-486654839562023940666993609071176490147633573849884203500247753535952784996939951658721936035970794477806304188003795491913079678122056640073248918969901 : Int) * 227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 * 37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) = N3.frac (-486654839562023940666993609071176490147633573849884203500247753535952784996939951658721936035970794477806304188003795491913079678122056640073248918969901) (1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-486654839562023940666993609071176490147633573849884203500247753535952784996939951658721936035970794477806304188003795491913079678122056640073248918969901 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000) * (1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 : Int) = (1904657853473234848789015106908062784121236985288990497033605872112265080935670359318495107139773388555677675891450179871194065341873501180137952204579283 : Int) * 1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) + ((q11EdgeS004G039082P00LogK : Rat) * L2.lo)) = N3.frac (1904657853473234848789015106908062784121236985288990497033605872112265080935670359318495107139773388555677675891450179871194065341873501180137952204579283) (1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-64051243341444981443704598794727881846970801027108900331071470290981240469790003440191214162826116146533203668030401122725695885512 : Int) * 37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000 + (612123570039127552698517295785809817846141837312232843263972907481280714675090191246620934293658541612207427008893518716586413790662471059703 : Int) * 227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125) * (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Int) = (-2433274197527318613976891116009167460085123733404503488662987194091808441728348068113718011823915100745361274715179146181456592743547360029080182965266719 : Int) * 227032185756378075604641372895356849587130544477176738830979391193639341896036229879069883875610456721055955213464443683624267578125 * 37336958478969695674560656617129898170953213990327270501017992542388540352493943139134014935197491847814649266920570276727500308480000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) = N3.frac (-2433274197527318613976891116009167460085123733404503488662987194091808441728348068113718011823915100745361274715179146181456592743547360029080182965266719) (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (829229801124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2433274197527318613976891116009167460085123733404503488662987194091808441728348068113718011823915100745361274715179146181456592743547360029080182965266719 : Int) * 829229801124 + (1 : Int) * 8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000) * (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Int) = (-2433274197516917591971952013522411725446253349412756109558857620633771217655530240095985337270723173426489118516218519811025974242427360029080182965266719 : Int) * 8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 * 829229801124 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) + ((q11EdgeS004G039082P00LogUp - q11EdgeS004G039082P00LogDown) / q11EdgeS004G039082P00LogDown)) = N3.frac (-2433274197516917591971952013522411725446253349412756109558857620633771217655530240095985337270723173426489118516218519811025974242427360029080182965266719) (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2433274197516917591971952013522411725446253349412756109558857620633771217655530240095985337270723173426489118516218519811025974242427360029080182965266719 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000) * (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Int) = (9523289267659376355325341241191068645299746469638731406065390892470849310978991627344683384250849943471210696781112598238200118818867732539823927794996961 : Int) * 8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) + ((q11EdgeS004G039082P00LogUp - q11EdgeS004G039082P00LogDown) / q11EdgeS004G039082P00LogDown)) + ((q11EdgeS004G039082P00LogK : Rat) * L2.hi)) = N3.frac (9523289267659376355325341241191068645299746469638731406065390892470849310978991627344683384250849943471210696781112598238200118818867732539823927794996961) (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1214048078593 : Int) * 1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 ≤ (1904657853473234848789015106908062784121236985288990497033605872112265080935670359318495107139773388555677675891450179871194065341873501180137952204579283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928761803126183954132783584983118068381644322904213717661616446494422423437294026053604223374878813349056716895796731881343378222568828692255212576964608 rfl
  have hInt115 : (1904657853473234848789015106908062784121236985288990497033605872112265080935670359318495107139773388555677675891450179871194065341873501180137952204579283 : Int) * 1099511627776 < ((1214048078593 : Int)+1) * 1724967481728399940164702335711401295498038486353119897147031255458350564285220173027991490006124123369036796131730346784810514251776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796205678602215986031918750728283227116394163448906179485414808963928140847926146974387266631245310019980079235933614903467136029207171307744787423035391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) + ((q11EdgeS004G039082P00LogK : Rat) * L2.lo))) = N3.frac (1214048078593) 1099511627776 := root129_rdn_cert (1214048078593 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1214048078631 : Int)-1) * 8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 < (9523289267659376355325341241191068645299746469638731406065390892470849310978991627344683384250849943471210696781112598238200118818867732539823927794996961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7903955646952932083156222305046945818597496751728608189512895746479860465081932187363309110187433123773057004410107947015446780369609594310999018083188735 rfl
  have hInt119 : (9523289267659376355325341241191068645299746469638731406065390892470849310978991627344683384250849943471210696781112598238200118818867732539823927794996961 : Int) * 1099511627776 ≤ (1214048078631 : Int) * 8624837408641999700823511678557006477490192431765599485735156277291752821426100865139957450030620616845183980658651733924052571258880000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 720881761689067617667289373510060658892695680036991296222260530811892356344168677776648339843187493072126976248543786908605790889270405689000981916811264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) + ((q11EdgeS004G039082P00LogUp - q11EdgeS004G039082P00LogDown) / q11EdgeS004G039082P00LogDown)) + ((q11EdgeS004G039082P00LogK : Rat) * L2.hi))) = N3.frac (1214048078631) 1099511627776 := root129_rup_cert (1214048078631 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082P00LogPositive.lo = N3.frac (1214048078593) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G039082P00LogPositive.hi = N3.frac (1214048078631) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1214048078593 : Int) * 1099511627776 = (1214048078593 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) + ((q11EdgeS004G039082P00LogK : Rat) * L2.lo))) = q11EdgeS004G039082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1214048078631 : Int) * 1099511627776 = (1214048078631 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082P00LogY * q11EdgeS004G039082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P00LogY) * q11EdgeS004G039082P00LogP6) / ((1 : Rat) - (q11EdgeS004G039082P00LogY ^ 2))))) + ((q11EdgeS004G039082P00LogUp - q11EdgeS004G039082P00LogDown) / q11EdgeS004G039082P00LogDown)) + ((q11EdgeS004G039082P00LogK : Rat) * L2.hi))) = q11EdgeS004G039082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082P00LogValue : QI := ⟨((1214048078593 : Rat) / 1099511627776), ((1214048078631 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082P00LogValue_exact : logI q11EdgeS004G039082P00LogArgument = q11EdgeS004G039082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P00LogArgument q11EdgeS004G039082P00LogK q11EdgeS004G039082P00LogPositive q11EdgeS004G039082P00LogValue q11EdgeS004G039082P00LogK_exact q11EdgeS004G039082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P00LogArgument = N3.frac (155243876423015560453747479697344062325318721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (155243876423015560453747479697344062325318721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155243876423015560453747479697344062325318720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P00LogPositive.lo = N3.frac (1214048078593) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082P00LogPositive.hi = N3.frac (1214048078631) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G039082P00LogValue.lo = N3.frac (1214048078593) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082P00LogValue.hi = N3.frac (1214048078631) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1214048078593 : Int) * 1099511627776 = (1214048078593 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082P00LogPositive.lo = q11EdgeS004G039082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1214048078631 : Int) * 1099511627776 = (1214048078631 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G039082P00LogPositive.hi = q11EdgeS004G039082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P00AtanMagnitude : Rat := ((9912108427628383801311 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082P00AtanReduced : Rat := ((7549435935350000000000 : Rat) / 9912108427628383801311)
def q11EdgeS004G039082P00AtanRatio : Rat := ((461418458514848596067 : Rat) / 62296741516563535205244)
def q11EdgeS004G039082P00AtanDown : Rat := ((8143844253 : Rat) / 1099511627776)
def q11EdgeS004G039082P00AtanUp : Rat := ((4071922127 : Rat) / 549755813888)
def q11EdgeS004G039082P00AtanIndex : Nat := 3
theorem q11EdgeS004G039082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P00AtanArgument = q11EdgeS004G039082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P00AtanArgument = N3.frac (9912108427628383801311) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (9912108427628383801311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9912108427628383801311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P00AtanMagnitude = N3.frac (9912108427628383801311) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9912108427628383801311 : Int) * 7549435935350000000000 = (9912108427628383801311 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P00AtanArgument = q11EdgeS004G039082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P00AtanMagnitude = q11EdgeS004G039082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P00AtanMagnitude = N3.frac (9912108427628383801311) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (1 : Int) * 7549435935350000000000 < (9912108427628383801311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362672492278383801310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9912108427628383801311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9912108427628383801311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7549435935350000000000 * (9912108427628383801311 : Int) = (7549435935350000000000 : Int) * 1 * (9912108427628383801311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082P00AtanMagnitude) = N3.frac (7549435935350000000000) (9912108427628383801311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082P00AtanReduced = N3.frac (7549435935350000000000) (9912108427628383801311) := rfl
  have hInt14 : (9912108427628383801311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9912108427628383801311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7549435935350000000000 : Int) * 9912108427628383801311 = (7549435935350000000000 : Int) * 9912108427628383801311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082P00AtanMagnitude) = q11EdgeS004G039082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082P00AtanIndex_exact : atIdx q11EdgeS004G039082P00AtanReduced = q11EdgeS004G039082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P00AtanReduced = N3.frac (7549435935350000000000) (9912108427628383801311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9912108427628383801311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9912108427628383801310 rfl
  have hInt12 : (1 : Int) * 9912108427628383801311 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50483379055171616198689 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (9912108427628383801311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9912108427628383801310 rfl
  have hInt24 : (3 : Int) * 9912108427628383801311 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30659162199914848596067 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (9912108427628383801311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9912108427628383801310 rfl
  have hInt36 : (5 : Int) * 9912108427628383801311 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10834945344658080993445 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G039082P00AtanIndex]
theorem q11EdgeS004G039082P00AtanRatio_exact : (q11EdgeS004G039082P00AtanReduced - (q11EdgeS004G039082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P00AtanReduced * ((q11EdgeS004G039082P00AtanIndex : Rat) / 4)) = q11EdgeS004G039082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P00AtanReduced = N3.frac (7549435935350000000000) (9912108427628383801311) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G039082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G039082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9912108427628383801311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39648433710513535205244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7549435935350000000000 : Int) * 4 - (3 : Int) * 9912108427628383801311) * (39648433710513535205244 : Int) = (461418458514848596067 : Int) * 9912108427628383801311 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082P00AtanReduced - ((q11EdgeS004G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (461418458514848596067) (39648433710513535205244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9912108427628383801311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3304036142542794600437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7549435935350000000000 : Int) * (3 : Int) * (3304036142542794600437 : Int) = (1887358983837500000000 : Int) * 9912108427628383801311 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082P00AtanReduced * ((q11EdgeS004G039082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1887358983837500000000) (3304036142542794600437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3304036142542794600437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3304036142542794600437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3304036142542794600437 + (1887358983837500000000 : Int) * 1) * (3304036142542794600437 : Int) = (5191395126380294600437 : Int) * 1 * 3304036142542794600437 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P00AtanReduced * ((q11EdgeS004G039082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5191395126380294600437) (3304036142542794600437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (39648433710513535205244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3304036142542794600437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62296741516563535205244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5191395126380294600437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (461418458514848596067 : Int) * 3304036142542794600437 * (62296741516563535205244 : Int) = (461418458514848596067 : Int) * 39648433710513535205244 * (5191395126380294600437 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P00AtanReduced - ((q11EdgeS004G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P00AtanReduced * ((q11EdgeS004G039082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (461418458514848596067) (62296741516563535205244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P00AtanRatio = N3.frac (461418458514848596067) (62296741516563535205244) := rfl
  have hInt35 : (62296741516563535205244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (62296741516563535205244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (461418458514848596067 : Int) * 62296741516563535205244 = (461418458514848596067 : Int) * 62296741516563535205244 := rfl
  have hBridge38 : ((q11EdgeS004G039082P00AtanReduced - ((q11EdgeS004G039082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P00AtanReduced * ((q11EdgeS004G039082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P00AtanDown_exact : rdn q11EdgeS004G039082P00AtanRatio = q11EdgeS004G039082P00AtanDown := by
  have hBridge1 : q11EdgeS004G039082P00AtanRatio = N3.frac (461418458514848596067) (62296741516563535205244) := rfl
  have hInt2 : 0 < (62296741516563535205244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8143844253 : Int) * 62296741516563535205244 ≤ (461418458514848596067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27261456837225956694260 rfl
  have hInt4 : (461418458514848596067 : Int) * 1099511627776 < ((8143844253 : Int)+1) * 62296741516563535205244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35035284679337578510983 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P00AtanRatio) = N3.frac (8143844253) 1099511627776 := root129_rdn_cert (8143844253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8143844253 : Int) * 1099511627776 = (8143844253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P00AtanRatio) = q11EdgeS004G039082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P00AtanUp_exact : rup q11EdgeS004G039082P00AtanRatio = q11EdgeS004G039082P00AtanUp := by
  have hBridge1 : q11EdgeS004G039082P00AtanRatio = N3.frac (461418458514848596067) (62296741516563535205244) := rfl
  have hInt2 : 0 < (62296741516563535205244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8143844254 : Int)-1) * 62296741516563535205244 < (461418458514848596067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27261456837225956694259 rfl
  have hInt4 : (461418458514848596067 : Int) * 1099511627776 ≤ (8143844254 : Int) * 62296741516563535205244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35035284679337578510984 rfl
  have hBridge5 : (rup q11EdgeS004G039082P00AtanRatio) = N3.frac (8143844254) 1099511627776 := root129_rup_cert (8143844254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P00AtanUp = N3.frac (4071922127) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8143844254 : Int) * 549755813888 = (4071922127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P00AtanRatio) = q11EdgeS004G039082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P00AtanH0 : Rat := ((994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G039082P00AtanH1 : Rat := ((822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G039082P00AtanH2 : Rat := ((136041893065250353440513672144923946603120852296729192023649718293761703957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G039082P00AtanH3 : Rat := ((16075832068800744794149673031660358645058326541751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G039082P00AtanH4 : Rat := ((13297587115967966831615855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G039082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P00AtanP1 : Rat := ((66322199217121128009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G039082P00AtanP2 : Rat := ((4398634108995502364976327809900564304081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G039082P00AtanP3 : Rat := ((291727087660023797398896770688746904655723633946706802104729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G039082P00AtanP4 : Rat := ((19347982024818656979350105193108586255299065121174533124513041042842895833254561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G039082P00AtanP5 : Rat := ((1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G039082P00AtanP6 : Rat := ((85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G039082P00AtanH6_exact : hsum (-q11EdgeS004G039082P00AtanDown ^ 2) 6 0 = q11EdgeS004G039082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge8 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (-66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P00AtanH5_exact : hsum (-q11EdgeS004G039082P00AtanDown ^ 2) 5 1 = q11EdgeS004G039082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge8 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (-66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-66322199217121128009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH6)) = q11EdgeS004G039082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P00AtanDown ^ 2) 5 0 q11EdgeS004G039082P00AtanH6 q11EdgeS004G039082P00AtanH5 q11EdgeS004G039082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_870a9e8bbf022b8c : q11EdgeS004G039082P00AtanH4 = N3.frac (13297587115967966831615855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanH4_exact : hsum (-q11EdgeS004G039082P00AtanDown ^ 2) 4 2 = q11EdgeS004G039082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge8 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (-66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P00AtanH4 = N3.frac (13297587115967966831615855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_870a9e8bbf022b8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66322199217121128009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-66322199217121128009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH5) = N3.frac (-66322199217121128009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-66322199217121128009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297587115967966831615855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH5)) = N3.frac (13297587115967966831615855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297587115967966831615855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297587115967966831615855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH5)) = q11EdgeS004G039082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P00AtanDown ^ 2) 4 1 q11EdgeS004G039082P00AtanH5 q11EdgeS004G039082P00AtanH4 q11EdgeS004G039082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bf21d11845167597 : q11EdgeS004G039082P00AtanH3 = N3.frac (16075832068800744794149673031660358645058326541751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanH3_exact : hsum (-q11EdgeS004G039082P00AtanDown ^ 2) 3 3 = q11EdgeS004G039082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge8 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (-66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P00AtanH3 = N3.frac (16075832068800744794149673031660358645058326541751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf21d11845167597
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P00AtanH4 = N3.frac (13297587115967966831615855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_870a9e8bbf022b8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66322199217121128009 : Int) * (13297587115967966831615855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-97991691312472298694304031250653022418775855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH4) = N3.frac (-97991691312472298694304031250653022418775855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-97991691312472298694304031250653022418775855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075832068800744794149673031660358645058326541751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH4)) = N3.frac (16075832068800744794149673031660358645058326541751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075832068800744794149673031660358645058326541751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075832068800744794149673031660358645058326541751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH4)) = q11EdgeS004G039082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P00AtanDown ^ 2) 3 2 q11EdgeS004G039082P00AtanH4 q11EdgeS004G039082P00AtanH3 q11EdgeS004G039082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1233bf34fb87a14a : q11EdgeS004G039082P00AtanH2 = N3.frac (136041893065250353440513672144923946603120852296729192023649718293761703957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanH2_exact : hsum (-q11EdgeS004G039082P00AtanDown ^ 2) 2 4 = q11EdgeS004G039082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge8 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (-66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P00AtanH2 = N3.frac (136041893065250353440513672144923946603120852296729192023649718293761703957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1233bf34fb87a14a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P00AtanH3 = N3.frac (16075832068800744794149673031660358645058326541751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf21d11845167597
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-66322199217121128009 : Int) * (16075832068800744794149673031660358645058326541751 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1066184537047987480047082456155823119081552538693550342791841154003759 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH3) = N3.frac (-1066184537047987480047082456155823119081552538693550342791841154003759) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1066184537047987480047082456155823119081552538693550342791841154003759 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136041893065250353440513672144923946603120852296729192023649718293761703957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH3)) = N3.frac (136041893065250353440513672144923946603120852296729192023649718293761703957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136041893065250353440513672144923946603120852296729192023649718293761703957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136041893065250353440513672144923946603120852296729192023649718293761703957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH3)) = q11EdgeS004G039082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P00AtanDown ^ 2) 2 3 q11EdgeS004G039082P00AtanH3 q11EdgeS004G039082P00AtanH2 q11EdgeS004G039082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ea98e8328c5a142 : q11EdgeS004G039082P00AtanH1 = N3.frac (822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanH1_exact : hsum (-q11EdgeS004G039082P00AtanDown ^ 2) 1 5 = q11EdgeS004G039082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge8 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (-66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P00AtanH1 = N3.frac (822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ea98e8328c5a142
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P00AtanH2 = N3.frac (136041893065250353440513672144923946603120852296729192023649718293761703957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1233bf34fb87a14a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-66322199217121128009 : Int) * (136041893065250353440513672144923946603120852296729192023649718293761703957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-9022597533747823204508993805206665402970244997058963812917029876346796429451865433989758831613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH2) = N3.frac (-9022597533747823204508993805206665402970244997058963812917029876346796429451865433989758831613) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-9022597533747823204508993805206665402970244997058963812917029876346796429451865433989758831613 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH2)) = N3.frac (822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH2)) = q11EdgeS004G039082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P00AtanDown ^ 2) 1 4 q11EdgeS004G039082P00AtanH2 q11EdgeS004G039082P00AtanH1 q11EdgeS004G039082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6fde9752cd9d4fc9 : q11EdgeS004G039082P00AtanH0 = N3.frac (994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanH0_exact : hsum (-q11EdgeS004G039082P00AtanDown ^ 2) 0 6 = q11EdgeS004G039082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge8 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (-66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P00AtanH0 = N3.frac (994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fde9752cd9d4fc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P00AtanH1 = N3.frac (822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ea98e8328c5a142
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-66322199217121128009 : Int) * (822327941036949138252469829893861944125832330372320139538172267921925554036258256162538434194086921 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-18179532509085859083773218115017867077878662303168402464199242965465168727782738638759841947139419292965349375104556763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH1) = N3.frac (-18179532509085859083773218115017867077878662303168402464199242965465168727782738638759841947139419292965349375104556763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-18179532509085859083773218115017867077878662303168402464199242965465168727782738638759841947139419292965349375104556763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH1)) = N3.frac (994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P00AtanDown ^ 2)) * q11EdgeS004G039082P00AtanH1)) = q11EdgeS004G039082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P00AtanDown ^ 2) 0 5 q11EdgeS004G039082P00AtanH1 q11EdgeS004G039082P00AtanH0 q11EdgeS004G039082P00AtanH1_exact hBridge33
theorem q11EdgeS004G039082P00AtanP0_exact : (q11EdgeS004G039082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e504b97a12d94c6e : q11EdgeS004G039082P00AtanP1 = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanP1_exact : (q11EdgeS004G039082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P00AtanP1 = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e504b97a12d94c6e
  have hBridge2 : q11EdgeS004G039082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge10 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (66322199217121128009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P00AtanP0 * (q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66322199217121128009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (66322199217121128009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P00AtanP0 * (q11EdgeS004G039082P00AtanDown ^ 2)) = q11EdgeS004G039082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00AtanDown ^ 2) 0 q11EdgeS004G039082P00AtanP0 q11EdgeS004G039082P00AtanP1 q11EdgeS004G039082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6056193d4e630da : q11EdgeS004G039082P00AtanP2 = N3.frac (4398634108995502364976327809900564304081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanP2_exact : (q11EdgeS004G039082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P00AtanP2 = N3.frac (4398634108995502364976327809900564304081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6056193d4e630da
  have hBridge2 : q11EdgeS004G039082P00AtanP1 = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e504b97a12d94c6e
  have hBridge3 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge10 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66322199217121128009 : Int) * (66322199217121128009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4398634108995502364976327809900564304081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P00AtanP1 * (q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (4398634108995502364976327809900564304081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4398634108995502364976327809900564304081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4398634108995502364976327809900564304081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P00AtanP1 * (q11EdgeS004G039082P00AtanDown ^ 2)) = q11EdgeS004G039082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00AtanDown ^ 2) 1 q11EdgeS004G039082P00AtanP1 q11EdgeS004G039082P00AtanP2 q11EdgeS004G039082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d3fd278e272298b : q11EdgeS004G039082P00AtanP3 = N3.frac (291727087660023797398896770688746904655723633946706802104729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanP3_exact : (q11EdgeS004G039082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P00AtanP3 = N3.frac (291727087660023797398896770688746904655723633946706802104729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d3fd278e272298b
  have hBridge2 : q11EdgeS004G039082P00AtanP2 = N3.frac (4398634108995502364976327809900564304081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6056193d4e630da
  have hBridge3 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge10 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4398634108995502364976327809900564304081 : Int) * (66322199217121128009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (291727087660023797398896770688746904655723633946706802104729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P00AtanP2 * (q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (291727087660023797398896770688746904655723633946706802104729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291727087660023797398896770688746904655723633946706802104729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (291727087660023797398896770688746904655723633946706802104729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P00AtanP2 * (q11EdgeS004G039082P00AtanDown ^ 2)) = q11EdgeS004G039082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00AtanDown ^ 2) 2 q11EdgeS004G039082P00AtanP2 q11EdgeS004G039082P00AtanP3 q11EdgeS004G039082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4d0505a6c729edbc : q11EdgeS004G039082P00AtanP4 = N3.frac (19347982024818656979350105193108586255299065121174533124513041042842895833254561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanP4_exact : (q11EdgeS004G039082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P00AtanP4 = N3.frac (19347982024818656979350105193108586255299065121174533124513041042842895833254561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d0505a6c729edbc
  have hBridge2 : q11EdgeS004G039082P00AtanP3 = N3.frac (291727087660023797398896770688746904655723633946706802104729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d3fd278e272298b
  have hBridge3 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge10 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291727087660023797398896770688746904655723633946706802104729 : Int) * (66322199217121128009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19347982024818656979350105193108586255299065121174533124513041042842895833254561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P00AtanP3 * (q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (19347982024818656979350105193108586255299065121174533124513041042842895833254561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19347982024818656979350105193108586255299065121174533124513041042842895833254561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19347982024818656979350105193108586255299065121174533124513041042842895833254561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P00AtanP3 * (q11EdgeS004G039082P00AtanDown ^ 2)) = q11EdgeS004G039082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00AtanDown ^ 2) 3 q11EdgeS004G039082P00AtanP3 q11EdgeS004G039082P00AtanP4 q11EdgeS004G039082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7c6af2b1881f8b7b : q11EdgeS004G039082P00AtanP5 = N3.frac (1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanP5_exact : (q11EdgeS004G039082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P00AtanP5 = N3.frac (1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c6af2b1881f8b7b
  have hBridge2 : q11EdgeS004G039082P00AtanP4 = N3.frac (19347982024818656979350105193108586255299065121174533124513041042842895833254561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d0505a6c729edbc
  have hBridge3 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge10 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19347982024818656979350105193108586255299065121174533124513041042842895833254561 : Int) * (66322199217121128009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P00AtanP4 * (q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P00AtanP4 * (q11EdgeS004G039082P00AtanDown ^ 2)) = q11EdgeS004G039082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00AtanDown ^ 2) 4 q11EdgeS004G039082P00AtanP4 q11EdgeS004G039082P00AtanP5 q11EdgeS004G039082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_91eaa6c357537968 : q11EdgeS004G039082P00AtanP6 = N3.frac (85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanP6_exact : (q11EdgeS004G039082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P00AtanP6 = N3.frac (85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_91eaa6c357537968
  have hBridge2 : q11EdgeS004G039082P00AtanP5 = N3.frac (1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c6af2b1881f8b7b
  have hBridge3 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8143844253 : Int) * (8143844253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (66322199217121128009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P00AtanDown ^ 2) = (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanDown) := pow_two q11EdgeS004G039082P00AtanDown
  have hBridge10 : (q11EdgeS004G039082P00AtanDown ^ 2) = N3.frac (66322199217121128009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1283200718299301589023679204313216545493154422454302772368608589096800783242343051787955257964099049 : Int) * (66322199217121128009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P00AtanP5 * (q11EdgeS004G039082P00AtanDown ^ 2)) = N3.frac (85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P00AtanP5 * (q11EdgeS004G039082P00AtanDown ^ 2)) = q11EdgeS004G039082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P00AtanDown ^ 2) 5 q11EdgeS004G039082P00AtanP5 q11EdgeS004G039082P00AtanP6 q11EdgeS004G039082P00AtanP5_exact hBridge19
def q11EdgeS004G039082P00AtanSeries : QI := ⟨((127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803 : Rat) / (5005 * 2 ^ 520)), ((127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G039082P00AtanShifted : QI := ⟨((1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G039082P00AtanPositive : QI := ⟨((1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G039082P00AtanValue : QI := ⟨((1011428179239 : Rat) / 1099511627776), ((1011428179241 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_601e0249bab01b9a : q11EdgeS004G039082P00AtanSeries.lo = N3.frac (127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fe03f2324f8cbd1 : q11EdgeS004G039082P00AtanSeries.hi = N3.frac (127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanSeries_exact : atser q11EdgeS004G039082P00AtanRatio = q11EdgeS004G039082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P00AtanRatio q11EdgeS004G039082P00AtanDown q11EdgeS004G039082P00AtanUp q11EdgeS004G039082P00AtanH0 q11EdgeS004G039082P00AtanP6 q11EdgeS004G039082P00AtanSeries
    q11EdgeS004G039082P00AtanDown_exact q11EdgeS004G039082P00AtanUp_exact q11EdgeS004G039082P00AtanH0_exact q11EdgeS004G039082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P00AtanDown = N3.frac (8143844253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082P00AtanUp = N3.frac (4071922127) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G039082P00AtanH0 = N3.frac (994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fde9752cd9d4fc9
  have hBridge7 : q11EdgeS004G039082P00AtanP6 = N3.frac (85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_91eaa6c357537968
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8143844253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8143844253 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8143844253 : Int) * (994148023530950721158445108003044553749858851576947884037339653025183869307756077193774701170905925683529755860132680392997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (8096186668063841798132408695226558695558737607976107012697998970698157718330272417580346467507474593681458899016034601035994399896241 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanH0) = N3.frac (8096186668063841798132408695226558695558737607976107012697998970698157718330272417580346467507474593681458899016034601035994399896241) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8143844253 : Int) * (85104693674599208967348076986330167912130695248300290266187696391475505416057905657680302238135661872276517344284163441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (693079370485210220027083701415726497511730571482764726902524511477026632972833548905515914693344147372890335801103406837900554573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanP6) = N3.frac (693079370485210220027083701415726497511730571482764726902524511477026632972833548905515914693344147372890335801103406837900554573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (693079370485210220027083701415726497511730571482764726902524511477026632972833548905515914693344147372890335801103406837900554573 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (693079370485210220027083701415726497511730571482764726902524511477026632972833548905515914693344147372890335801103406837900554573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanP6) / (13 : Rat)) = N3.frac (693079370485210220027083701415726497511730571482764726902524511477026632972833548905515914693344147372890335801103406837900554573) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8096186668063841798132408695226558695558737607976107012697998970698157718330272417580346467507474593681458899016034601035994399896241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (693079370485210220027083701415726497511730571482764726902524511477026632972833548905515914693344147372890335801103406837900554573 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanH0) - ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanP6) / (13 : Rat))) = N3.frac (127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8096186668063841798132408695226558695558737607976107012697998970698157718330272417580346467507474593681458899016034601035994399896241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (693079370485210220027083701415726497511730571482764726902524511477026632972833548905515914693344147372890335801103406837900554573 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (127239958344747477061987425089061745217345977176462465193186843213081906739328219528705960350069120123082589388451728222906652685226836365802345379980518008013 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanH0) + ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanP6) / (13 : Rat))) = N3.frac (127239958344747477061987425089061745217345977176462465193186843213081906739328219528705960350069120123082589388451728222906652685226836365802345379980518008013) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4071922127 : Int) * 1099511627776 - (8143844253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G039082P00AtanUp - q11EdgeS004G039082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((127239958344747477061987425089061745217345977176462465193186843213081906739328219528705960350069120123082589388451728222906652685226836365802345379980518008013 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanH0) + ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P00AtanUp - q11EdgeS004G039082P00AtanDown)) = N3.frac (127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082P00AtanSeries.lo = N3.frac (127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_601e0249bab01b9a
  have hBridge52 : q11EdgeS004G039082P00AtanSeries.hi = N3.frac (127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fe03f2324f8cbd1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanH0) - ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanP6) / (13 : Rat))) = q11EdgeS004G039082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanH0) + ((q11EdgeS004G039082P00AtanDown * q11EdgeS004G039082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P00AtanUp - q11EdgeS004G039082P00AtanDown)) = q11EdgeS004G039082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c8cb6c73898eae17 : q11EdgeS004G039082P00AtanShifted.lo = N3.frac (1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d5ae33e78a79601 : q11EdgeS004G039082P00AtanShifted.hi = N3.frac (1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanShifted_exact : atanS q11EdgeS004G039082P00AtanReduced = q11EdgeS004G039082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P00AtanReduced q11EdgeS004G039082P00AtanRatio q11EdgeS004G039082P00AtanIndex q11EdgeS004G039082P00AtanSeries q11EdgeS004G039082P00AtanShifted
    q11EdgeS004G039082P00AtanIndex_exact q11EdgeS004G039082P00AtanRatio_exact q11EdgeS004G039082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P00AtanSeries.lo = N3.frac (127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_601e0249bab01b9a
  have hBridge9 : q11EdgeS004G039082P00AtanSeries.hi = N3.frac (127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fe03f2324f8cbd1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (127239958344747477061987424555390629943734107755608015103077440129049366697599379813762086512758612734000756731204473909031659208101277798952722114797090986803 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G039082P00AtanSeries.lo) = N3.frac (1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (127239958360371828556318966207126639352460774536734198897225023823131987322253205081498887278771252168915366704106662013169292832818553484077183247938500338893 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G039082P00AtanSeries.hi) = N3.frac (1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P00AtanShifted.lo = N3.frac (1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8cb6c73898eae17
  have hBridge21 : q11EdgeS004G039082P00AtanShifted.hi = N3.frac (1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d5ae33e78a79601
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G039082P00AtanSeries.lo) = q11EdgeS004G039082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G039082P00AtanSeries.hi) = q11EdgeS004G039082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa68beb65d236ef8 : q11EdgeS004G039082P00AtanPositive.lo = N3.frac (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaeb288760ac81ab : q11EdgeS004G039082P00AtanPositive.hi = N3.frac (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P00AtanPositive_exact : atanP q11EdgeS004G039082P00AtanMagnitude = q11EdgeS004G039082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P00AtanMagnitude q11EdgeS004G039082P00AtanReduced q11EdgeS004G039082P00AtanShifted q11EdgeS004G039082P00AtanPositive
    q11EdgeS004G039082P00AtanReduced_exact q11EdgeS004G039082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P00AtanMagnitude = N3.frac (9912108427628383801311) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (1 : Int) * 7549435935350000000000 < (9912108427628383801311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362672492278383801310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082P00AtanShifted.lo = N3.frac (1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8cb6c73898eae17
  have hBridge24 : q11EdgeS004G039082P00AtanShifted.hi = N3.frac (1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d5ae33e78a79601
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1066403006121081328785651845114359675544583465841759595469646725519292564732359750494157420616331139903589652767843561504327717072666517927352867945433665490207687046157494589 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082P00AtanShifted.hi) = N3.frac (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1066403006119591274510948752749455952760496392178922817752021646790360065570480833746649502965873254761706630891159613166012867443838997887569165199222546767937582971126355651 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082P00AtanShifted.lo) = N3.frac (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082P00AtanPositive.lo = N3.frac (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa68beb65d236ef8
  have hBridge46 : q11EdgeS004G039082P00AtanPositive.hi = N3.frac (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaeb288760ac81ab
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082P00AtanShifted.hi) = q11EdgeS004G039082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082P00AtanShifted.lo) = q11EdgeS004G039082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082P00AtanValue_exact : atanI q11EdgeS004G039082P00AtanArgument = q11EdgeS004G039082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P00AtanArgument q11EdgeS004G039082P00AtanMagnitude q11EdgeS004G039082P00AtanPositive q11EdgeS004G039082P00AtanValue
    q11EdgeS004G039082P00AtanMagnitude_exact q11EdgeS004G039082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P00AtanArgument = N3.frac (9912108427628383801311) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (9912108427628383801311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9912108427628383801311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P00AtanPositive.lo = N3.frac (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa68beb65d236ef8
  have hBridge10 : q11EdgeS004G039082P00AtanPositive.hi = N3.frac (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaeb288760ac81ab
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1011428179239 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1481257362184603829607015653016600657229448811473725527455947709962256996015862168396660615659049535182444874055681676599412978540627709826747888580334840015890961025441202176 rfl
  have hInt13 : (1507082880374529441211344669092906819669797957928454466517884644110998230177051544240132129128100788039374439009695671207919973533970381562325328941079106081290637368525395651 : Int) * 1099511627776 < ((1011428179239 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 157074637067415176334585790245612718454980532570828399680439619769857969084677446322416065550065495471573911350162138940700258360587929396443039478147847984109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P00AtanPositive.lo) = N3.frac (1011428179239) 1099511627776 := root129_rdn_cert (1011428179239 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1011428179241 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1481257372992794385577062979994922327078439214990941629288722700003098166952239517485013334914900055519001963215230188332424546963914304689765111372438592886401430671016853503 rfl
  have hInt17 : (1507082880376019495494239421454070637483593038807602311113931869560153498974612397636300621604061371254852844292425194699504917089827120679809597871796302999676696083848948029 : Int) * 1099511627776 ≤ (1011428179241 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157074626259224620364538463267291048605990129053612297847664629729016798148300097234063346294214975135016822190613627207688689937301334533425816686044095113598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G039082P00AtanPositive.hi) = N3.frac (1011428179241) 1099511627776 := root129_rup_cert (1011428179241 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P00AtanValue.lo = N3.frac (1011428179239) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082P00AtanValue.hi = N3.frac (1011428179241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1011428179239 : Int) * 1099511627776 = (1011428179239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P00AtanPositive.lo) = q11EdgeS004G039082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1011428179241 : Int) * 1099511627776 = (1011428179241 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P00AtanPositive.hi) = q11EdgeS004G039082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P00 : EV := ⟨⟨((383922395893 : Rat) / 1099511627776), ((191961197961 : Rat) / 549755813888)⟩, ⟨((1214048078593 : Rat) / 2199023255552), ((1214048078631 : Rat) / 2199023255552)⟩, ⟨((1011428179239 : Rat) / 1099511627776), ((1011428179241 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G039082P00AtU_exact : edge q11EdgeS004G039082P00U q11EdgeS004G039082Y = q11EdgeS004G039082P00 := by
  refine q11Edge082_exact q11EdgeS004G039082P00U q11EdgeS004G039082Y q11EdgeS004G039082P00LogArgument q11EdgeS004G039082P00AtanArgument q11EdgeS004G039082P00LogValue q11EdgeS004G039082P00AtanValue q11EdgeS004G039082P00
    q11EdgeS004G039082P00LogArgument_exact q11EdgeS004G039082P00AtanArgument_exact q11EdgeS004G039082P00LogValue_exact q11EdgeS004G039082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P00U = N3.frac (9912108427628383801311) (7173642109874103445000) := rfl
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
  have hInt17 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (9912108427628383801311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9912108427628383801311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P00LogValue.lo = N3.frac (1214048078593) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082P00LogValue.hi = N3.frac (1214048078631) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1214048078593 : Int) * (2199023255552 : Int) = (1214048078593 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.lo) = N3.frac (1214048078593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1214048078631 : Int) * (2199023255552 : Int) = (1214048078631 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.hi) = N3.frac (1214048078631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P00AtanValue.lo = N3.frac (1011428179239) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082P00AtanValue.hi = N3.frac (1011428179241) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1214048078593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-984975176959 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.lo) - (1 : Rat)) = N3.frac (-984975176959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9912108427628383801311 : Int) * (-984975176959 : Int) * (15775005826620269042481118576640000 : Int) = (-9763180752540062579387471321193249 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.lo) - (1 : Rat))) = N3.frac (-9763180752540062579387471321193249) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (1011428179239 : Int) * (12324223302047085189438373888 : Int) = (11930800378707074087810390625 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P00AtanValue.lo) = N3.frac (11930800378707074087810390625) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9763180752540062579387471321193249 : Int) * 12324223302047085189438373888 + (11930800378707074087810390625 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (5508243732204992253009828678806751 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P00AtanValue.lo)) = N3.frac (5508243732204992253009828678806751) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1214048078631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-984975176921 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.hi) - (1 : Rat)) = N3.frac (-984975176921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9912108427628383801311 : Int) * (-984975176921 : Int) * (15775005826620269042481118576640000 : Int) = (-9763180752163402459137592736743431 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.hi) - (1 : Rat))) = N3.frac (-9763180752163402459137592736743431) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (1011428179241 : Int) * (12324223302047085189438373888 : Int) = (11930800378730666075108359375 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P00AtanValue.hi) = N3.frac (11930800378730666075108359375) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9763180752163402459137592736743431 : Int) * 12324223302047085189438373888 + (11930800378730666075108359375 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (5508243732611850117001107263256569 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge77 : ((q11EdgeS004G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P00AtanValue.hi)) = N3.frac (5508243732611850117001107263256569) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (383922395893 : Int) * 15775005826620269042481118576640000 ≤ (5508243732204992253009828678806751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1571816314698324803439523608395776 rfl
  have hInt80 : (5508243732204992253009828678806751 : Int) * 1099511627776 < ((383922395893 : Int)+1) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14203189511921944239041594968244223 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P00AtanValue.lo))) = N3.frac (383922395893) 1099511627776 := root129_rdn_cert (383922395893 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((383922395922 : Int)-1) * 15775005826620269042481118576640000 < (5508243732611850117001107263256569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7216605479847924269876674029420543 rfl
  have hInt84 : (5508243732611850117001107263256569 : Int) * 1099511627776 ≤ (383922395922 : Int) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8558400346772344772604444547219456 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P00AtanValue.hi))) = N3.frac (383922395922) 1099511627776 := root129_rup_cert (383922395922 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P00.g.lo = N3.frac (383922395893) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (383922395893 : Int) * 1099511627776 = (383922395893 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P00AtanValue.lo))) = q11EdgeS004G039082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P00.g.hi = N3.frac (191961197961) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (383922395922 : Int) * 549755813888 = (191961197961 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P00AtanValue.hi))) = q11EdgeS004G039082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P00.l.lo = N3.frac (1214048078593) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1214048078593 : Int) * 2199023255552 = (1214048078593 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.lo) = q11EdgeS004G039082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P00.l.hi = N3.frac (1214048078631) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1214048078631 : Int) * 2199023255552 = (1214048078631 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P00LogValue.hi) = q11EdgeS004G039082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P00.a.lo = N3.frac (1011428179239) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1011428179239 : Int) * 1099511627776 = (1011428179239 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082P00AtanValue.lo = q11EdgeS004G039082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P00.a.hi = N3.frac (1011428179241) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1011428179241 : Int) * 1099511627776 = (1011428179241 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G039082P00AtanValue.hi = q11EdgeS004G039082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P00_exact : edge (q11EdgeS004G039082X - pinnedEdge 0) q11EdgeS004G039082Y = q11EdgeS004G039082P00 := by
  rw [q11EdgeS004G039082P00U_exact]
  exact q11EdgeS004G039082P00AtU_exact

end Li2Lean.P0.Q11Data
end
