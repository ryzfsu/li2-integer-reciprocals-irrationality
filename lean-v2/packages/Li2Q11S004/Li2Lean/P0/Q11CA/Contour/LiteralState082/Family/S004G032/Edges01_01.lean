/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G032.Coordinates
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
def q11EdgeS004G032082P01U : Rat := ((293261317107914113847 : Rat) / 202222834904961702500)
def q11EdgeS004G032082P01LogArgument : Rat := ((123671910037666944323502831465383277139409 : Rat) / 40894074956999397100985452991698506250000)
def q11EdgeS004G032082P01AtanArgument : Rat := ((41894473872559159121 : Rat) / 27726694543750000000)
theorem q11EdgeS004G032082P01U_exact : q11EdgeS004G032082X - pinnedEdge 1 = q11EdgeS004G032082P01U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (12 : Int) * 404445669809923405000) * (202222834904961702500 : Int) = (293261317107914113847 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 1) = N3.frac (293261317107914113847) (202222834904961702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P01U = N3.frac (293261317107914113847) (202222834904961702500) := rfl
  have hInt9 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293261317107914113847 : Int) * 202222834904961702500 = (293261317107914113847 : Int) * 202222834904961702500 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 1) = q11EdgeS004G032082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P01LogArgument_exact : q11EdgeS004G032082P01U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P01LogArgument := by
  have hBridge1 : q11EdgeS004G032082P01U = N3.frac (293261317107914113847) (202222834904961702500) := rfl
  have hInt2 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293261317107914113847 : Int) * (293261317107914113847 : Int) * (40894074956999397100985452991698506250000 : Int) = (86002200111868559310963768965383277139409 : Int) * 202222834904961702500 * 202222834904961702500 := rfl
  have hBridge6 : (q11EdgeS004G032082P01U * q11EdgeS004G032082P01U) = N3.frac (86002200111868559310963768965383277139409) (40894074956999397100985452991698506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01U ^ 2) = (q11EdgeS004G032082P01U * q11EdgeS004G032082P01U) := pow_two q11EdgeS004G032082P01U
  have hBridge8 : (q11EdgeS004G032082P01U ^ 2) = N3.frac (86002200111868559310963768965383277139409) (40894074956999397100985452991698506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt10 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77634744722500000 : Int) * (77634744722500000 : Int) * (6543051993119903536157672478671761 : Int) = (6027153588127741602006250000000000 : Int) * 80889133961984681 * 80889133961984681 := rfl
  have hBridge14 : (q11EdgeS004G032082Y * q11EdgeS004G032082Y) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G032082Y ^ 2) = (q11EdgeS004G032082Y * q11EdgeS004G032082Y) := pow_two q11EdgeS004G032082Y
  have hBridge16 : (q11EdgeS004G032082Y ^ 2) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := hBridge15.trans hBridge14
  have hInt17 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((86002200111868559310963768965383277139409 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 40894074956999397100985452991698506250000) * (40894074956999397100985452991698506250000 : Int) = (123671910037666944323502831465383277139409 : Int) * 40894074956999397100985452991698506250000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P01U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (123671910037666944323502831465383277139409) (40894074956999397100985452991698506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P01LogArgument = N3.frac (123671910037666944323502831465383277139409) (40894074956999397100985452991698506250000) := rfl
  have hInt23 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123671910037666944323502831465383277139409 : Int) * 40894074956999397100985452991698506250000 = (123671910037666944323502831465383277139409 : Int) * 40894074956999397100985452991698506250000 := rfl
  have hBridge26 : ((q11EdgeS004G032082P01U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P01AtanArgument_exact : q11EdgeS004G032082P01U / q11EdgeS004G032082Y = q11EdgeS004G032082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P01U = N3.frac (293261317107914113847) (202222834904961702500) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27726694543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (293261317107914113847 : Int) * 80889133961984681 * (27726694543750000000 : Int) = (41894473872559159121 : Int) * 202222834904961702500 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P01U / q11EdgeS004G032082Y) = N3.frac (41894473872559159121) (27726694543750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P01AtanArgument = N3.frac (41894473872559159121) (27726694543750000000) := rfl
  have hInt10 : (27726694543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27726694543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41894473872559159121 : Int) * 27726694543750000000 = (41894473872559159121 : Int) * 27726694543750000000 := rfl
  have hBridge13 : (q11EdgeS004G032082P01U / q11EdgeS004G032082Y) = q11EdgeS004G032082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P01LogK : Int := 2
def q11EdgeS004G032082P01LogDown : Rat := ((831286092537 : Rat) / 1099511627776)
def q11EdgeS004G032082P01LogUp : Rat := ((415643046269 : Rat) / 549755813888)
def q11EdgeS004G032082P01LogY : Rat := ((-268225535239 : Rat) / 1930797720313)
theorem q11EdgeS004G032082P01LogK_exact : logRed q11EdgeS004G032082P01LogArgument = q11EdgeS004G032082P01LogK := by
  have hBridge1 : q11EdgeS004G032082P01LogArgument = N3.frac (123671910037666944323502831465383277139409) (40894074956999397100985452991698506250000) := rfl
  have hInt2 : (40894074956999397100985452991698506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16704942534055839131033873701875577631489 : Int) * 123671910037666944323502831465383277139409 + (-50519107044932594103112731151992798973917 : Int) * 40894074956999397100985452991698506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P01LogArgument.num = (123671910037666944323502831465383277139409 : Int) ∧ q11EdgeS004G032082P01LogArgument.den = (40894074956999397100985452991698506250000 : Nat) := N3.canonical hInt2 (16704942534055839131033873701875577631489) (-50519107044932594103112731151992798973917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 123671910037666944323502831465383277139409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (123671910037666944323502831465383277139409 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 123671910037666944323502831465383277139409 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40894074956999397100985452991698506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40894074956999397100985452991698506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40894074956999397100985452991698506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123671910037666944323502831465383277139409 : Int) * 1 * (163576299827997588403941811966794025000000 : Int) = (123671910037666944323502831465383277139409 : Int) * 40894074956999397100985452991698506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P01LogArgument / pow2z (2 : Int)) = N3.frac (123671910037666944323502831465383277139409) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (123671910037666944323502831465383277139409 : Int) * 3 ≤ (4 : Int) * 163576299827997588403941811966794025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283289469198989520645258753471026268581773 rfl
  have hBridge42 : (q11EdgeS004G032082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt45 : (2 : Int) * 163576299827997588403941811966794025000000 ≤ (123671910037666944323502831465383277139409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43863130457005656162624870462561781418227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 123671910037666944323502831465383277139409 : Int) - (Nat.log2 40894074956999397100985452991698506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G032082P01LogDown_exact : rdn (q11EdgeS004G032082P01LogArgument / pow2z q11EdgeS004G032082P01LogK) = q11EdgeS004G032082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogArgument = N3.frac (123671910037666944323502831465383277139409) (40894074956999397100985452991698506250000) := rfl
  have hInt10 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123671910037666944323502831465383277139409 : Int) * 1 * (163576299827997588403941811966794025000000 : Int) = (123671910037666944323502831465383277139409 : Int) * 40894074956999397100985452991698506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P01LogArgument / pow2z q11EdgeS004G032082P01LogK) = N3.frac (123671910037666944323502831465383277139409) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163576299827997588403941811966794025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (831286092537 : Int) * 163576299827997588403941811966794025000000 ≤ (123671910037666944323502831465383277139409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5354969110550120456766605912227043624384 rfl
  have hInt18 : (123671910037666944323502831465383277139409 : Int) * 1099511627776 < ((831286092537 : Int)+1) * 163576299827997588403941811966794025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158221330717447467947175206054566981375615 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P01LogArgument / pow2z q11EdgeS004G032082P01LogK)) = N3.frac (831286092537) 1099511627776 := root129_rdn_cert (831286092537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P01LogDown = N3.frac (831286092537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (831286092537 : Int) * 1099511627776 = (831286092537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P01LogArgument / pow2z q11EdgeS004G032082P01LogK)) = q11EdgeS004G032082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P01LogUp_exact : rup (q11EdgeS004G032082P01LogArgument / pow2z q11EdgeS004G032082P01LogK) = q11EdgeS004G032082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogArgument = N3.frac (123671910037666944323502831465383277139409) (40894074956999397100985452991698506250000) := rfl
  have hInt10 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123671910037666944323502831465383277139409 : Int) * 1 * (163576299827997588403941811966794025000000 : Int) = (123671910037666944323502831465383277139409 : Int) * 40894074956999397100985452991698506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P01LogArgument / pow2z q11EdgeS004G032082P01LogK) = N3.frac (123671910037666944323502831465383277139409) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163576299827997588403941811966794025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((831286092538 : Int)-1) * 163576299827997588403941811966794025000000 < (123671910037666944323502831465383277139409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5354969110550120456766605912227043624383 rfl
  have hInt18 : (123671910037666944323502831465383277139409 : Int) * 1099511627776 ≤ (831286092538 : Int) * 163576299827997588403941811966794025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158221330717447467947175206054566981375616 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P01LogArgument / pow2z q11EdgeS004G032082P01LogK)) = N3.frac (831286092538) 1099511627776 := root129_rup_cert (831286092538 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P01LogUp = N3.frac (415643046269) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (831286092538 : Int) * 549755813888 = (415643046269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P01LogArgument / pow2z q11EdgeS004G032082P01LogK)) = q11EdgeS004G032082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P01LogY_exact : logCoordinate q11EdgeS004G032082P01LogDown = q11EdgeS004G032082P01LogY := by
  have hBridge1 : q11EdgeS004G032082P01LogDown = N3.frac (831286092537) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((831286092537 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-268225535239 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P01LogDown - (1 : Rat)) = N3.frac (-268225535239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((831286092537 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1930797720313 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P01LogDown + (1 : Rat)) = N3.frac (1930797720313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-268225535239 : Int) * 1099511627776 * (1930797720313 : Int) = (-268225535239 : Int) * 1099511627776 * (1930797720313 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P01LogDown - (1 : Rat)) / (q11EdgeS004G032082P01LogDown + (1 : Rat))) = N3.frac (-268225535239) (1930797720313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P01LogDown = ((q11EdgeS004G032082P01LogDown - (1 : Rat)) / (q11EdgeS004G032082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P01LogDown = N3.frac (-268225535239) (1930797720313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt23 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-268225535239 : Int) * 1930797720313 = (-268225535239 : Int) * 1930797720313 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P01LogDown = q11EdgeS004G032082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P01LogH0 : Rat := ((358748736848613255664333259880197399310949348636791509123141980672510908743274534912182020755226456120032436865053449535813876 : Rat) / 356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255)
def q11EdgeS004G032082P01LogH1 : Rat := ((32243903531127836258007385027317199421438811368460585865261816066278730619120913817732145845893226501 : Rat) / 95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895)
def q11EdgeS004G032082P01LogH2 : Rat := ((5201057291207976681280319350886872254771838052324200306828118059842798579616 : Rat) / 25646367617457472372949432646190834724541356166544858173655198660418620783455)
def q11EdgeS004G032082P01LogH3 : Rat := ((199551962812682237068554073286768214475682454883385 : Rat) / 1375885532669961127755453818960435272988681719211139)
def q11EdgeS004G032082P01LogH4 : Rat := ((41655282644212887778081748 : Rat) / 369070003839821899508978931)
def q11EdgeS004G032082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P01LogP1 : Rat := ((71944937754248030787121 : Rat) / 3727979836765877772817969)
def q11EdgeS004G032082P01LogP2 : Rat := ((5176074068462623683597053459003827862819468641 : Rat) / 13897833663332940684398523423842780535239209284961)
def q11EdgeS004G032082P01LogP3 : Rat := ((372392326666920821117313583320452180064310557445467076331350206172561 : Rat) / 51810843671631257319089762921597645908164355892009814492232724566502264209)
def q11EdgeS004G032082P01LogP4 : Rat := ((26791742762211217528032711413343735656612379543338161428078746747835923108413679937582386881 : Rat) / 193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521)
def q11EdgeS004G032082P01LogP5 : Rat := ((1927530265355111245500521775726794132115295451888731091582456145294268755226589359703382907452893930841880374159601 : Rat) / 720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849)
def q11EdgeS004G032082P01LogP6 : Rat := ((138676044960402668112196029967987765030657101017892540913599714090386047742915834669107567021521470003205463114122759333870681824909298721 : Rat) / 2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681)
theorem q11EdgeS004G032082P01LogH6_exact : hsum (q11EdgeS004G032082P01LogY ^ 2) 6 0 = q11EdgeS004G032082P01LogH6 := by
  have hBridge1 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt2 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge6 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge8 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P01LogH5_exact : hsum (q11EdgeS004G032082P01LogY ^ 2) 5 1 = q11EdgeS004G032082P01LogH5 := by
  have hBridge1 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt2 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge6 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge8 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71944937754248030787121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3727979836765877772817969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH6)) = q11EdgeS004G032082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 5 0 q11EdgeS004G032082P01LogH6 q11EdgeS004G032082P01LogH5 q11EdgeS004G032082P01LogH6_exact hBridge32
theorem q11EdgeS004G032082P01LogH4_exact : hsum (q11EdgeS004G032082P01LogY ^ 2) 4 2 = q11EdgeS004G032082P01LogH4 := by
  have hBridge1 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt2 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge6 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge8 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogH4 = N3.frac (41655282644212887778081748) (369070003839821899508978931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41007778204424655500997659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71944937754248030787121 : Int) * (1 : Int) * (41007778204424655500997659 : Int) = (71944937754248030787121 : Int) * 3727979836765877772817969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH5) = N3.frac (71944937754248030787121) (41007778204424655500997659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41007778204424655500997659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369070003839821899508978931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41007778204424655500997659 + (71944937754248030787121 : Int) * 9) * (369070003839821899508978931 : Int) = (41655282644212887778081748 : Int) * 9 * 41007778204424655500997659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH5)) = N3.frac (41655282644212887778081748) (369070003839821899508978931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369070003839821899508978931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369070003839821899508978931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41655282644212887778081748 : Int) * 369070003839821899508978931 = (41655282644212887778081748 : Int) * 369070003839821899508978931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH5)) = q11EdgeS004G032082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 4 1 q11EdgeS004G032082P01LogH5 q11EdgeS004G032082P01LogH4 q11EdgeS004G032082P01LogH5_exact hBridge32
theorem q11EdgeS004G032082P01LogH3_exact : hsum (q11EdgeS004G032082P01LogY ^ 2) 3 3 = q11EdgeS004G032082P01LogH3 := by
  have hBridge1 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt2 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge6 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge8 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogH3 = N3.frac (199551962812682237068554073286768214475682454883385) (1375885532669961127755453818960435272988681719211139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P01LogH4 = N3.frac (41655282644212887778081748) (369070003839821899508978931) := rfl
  have hInt19 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369070003839821899508978931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1375885532669961127755453818960435272988681719211139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71944937754248030787121 : Int) * (41655282644212887778081748 : Int) * (1375885532669961127755453818960435272988681719211139 : Int) = (2996886716973504532060670578134604048727923567508 : Int) * 3727979836765877772817969 * 369070003839821899508978931 := rfl
  have hBridge23 : ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH4) = N3.frac (2996886716973504532060670578134604048727923567508) (1375885532669961127755453818960435272988681719211139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1375885532669961127755453818960435272988681719211139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1375885532669961127755453818960435272988681719211139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1375885532669961127755453818960435272988681719211139 + (2996886716973504532060670578134604048727923567508 : Int) * 7) * (1375885532669961127755453818960435272988681719211139 : Int) = (199551962812682237068554073286768214475682454883385 : Int) * 7 * 1375885532669961127755453818960435272988681719211139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH4)) = N3.frac (199551962812682237068554073286768214475682454883385) (1375885532669961127755453818960435272988681719211139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1375885532669961127755453818960435272988681719211139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1375885532669961127755453818960435272988681719211139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199551962812682237068554073286768214475682454883385 : Int) * 1375885532669961127755453818960435272988681719211139 = (199551962812682237068554073286768214475682454883385 : Int) * 1375885532669961127755453818960435272988681719211139 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH4)) = q11EdgeS004G032082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 3 2 q11EdgeS004G032082P01LogH4 q11EdgeS004G032082P01LogH3 q11EdgeS004G032082P01LogH4_exact hBridge32
theorem q11EdgeS004G032082P01LogH2_exact : hsum (q11EdgeS004G032082P01LogY ^ 2) 2 4 = q11EdgeS004G032082P01LogH2 := by
  have hBridge1 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt2 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge6 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge8 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogH2 = N3.frac (5201057291207976681280319350886872254771838052324200306828118059842798579616) (25646367617457472372949432646190834724541356166544858173655198660418620783455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P01LogH3 = N3.frac (199551962812682237068554073286768214475682454883385) (1375885532669961127755453818960435272988681719211139) := rfl
  have hInt19 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1375885532669961127755453818960435272988681719211139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5129273523491494474589886529238166944908271233308971634731039732083724156691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71944937754248030787121 : Int) * (199551962812682237068554073286768214475682454883385 : Int) * (5129273523491494474589886529238166944908271233308971634731039732083724156691 : Int) = (14356753543296441338086564329741061972713363803045734419415665551814884585 : Int) * 3727979836765877772817969 * 1375885532669961127755453818960435272988681719211139 := rfl
  have hBridge23 : ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH3) = N3.frac (14356753543296441338086564329741061972713363803045734419415665551814884585) (5129273523491494474589886529238166944908271233308971634731039732083724156691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5129273523491494474589886529238166944908271233308971634731039732083724156691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25646367617457472372949432646190834724541356166544858173655198660418620783455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5129273523491494474589886529238166944908271233308971634731039732083724156691 + (14356753543296441338086564329741061972713363803045734419415665551814884585 : Int) * 5) * (25646367617457472372949432646190834724541356166544858173655198660418620783455 : Int) = (5201057291207976681280319350886872254771838052324200306828118059842798579616 : Int) * 5 * 5129273523491494474589886529238166944908271233308971634731039732083724156691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH3)) = N3.frac (5201057291207976681280319350886872254771838052324200306828118059842798579616) (25646367617457472372949432646190834724541356166544858173655198660418620783455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25646367617457472372949432646190834724541356166544858173655198660418620783455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25646367617457472372949432646190834724541356166544858173655198660418620783455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5201057291207976681280319350886872254771838052324200306828118059842798579616 : Int) * 25646367617457472372949432646190834724541356166544858173655198660418620783455 = (5201057291207976681280319350886872254771838052324200306828118059842798579616 : Int) * 25646367617457472372949432646190834724541356166544858173655198660418620783455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH3)) = q11EdgeS004G032082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 2 3 q11EdgeS004G032082P01LogH3 q11EdgeS004G032082P01LogH2 q11EdgeS004G032082P01LogH3_exact hBridge32
theorem q11EdgeS004G032082P01LogH1_exact : hsum (q11EdgeS004G032082P01LogY ^ 2) 1 5 = q11EdgeS004G032082P01LogH1 := by
  have hBridge1 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt2 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge6 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge8 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogH1 = N3.frac (32243903531127836258007385027317199421438811368460585865261816066278730619120913817732145845893226501) (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P01LogH2 = N3.frac (5201057291207976681280319350886872254771838052324200306828118059842798579616) (25646367617457472372949432646190834724541356166544858173655198660418620783455) := rfl
  have hInt19 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25646367617457472372949432646190834724541356166544858173655198660418620783455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71944937754248030787121 : Int) * (5201057291207976681280319350886872254771838052324200306828118059842798579616 : Int) * (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 : Int) = (374189743072235756136795803293969480019956236861410021142958565977932838668870657935689617265925536 : Int) * 3727979836765877772817969 * 25646367617457472372949432646190834724541356166544858173655198660418620783455 := rfl
  have hBridge23 : ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH2) = N3.frac (374189743072235756136795803293969480019956236861410021142958565977932838668870657935689617265925536) (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 + (374189743072235756136795803293969480019956236861410021142958565977932838668870657935689617265925536 : Int) * 3) * (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 : Int) = (32243903531127836258007385027317199421438811368460585865261816066278730619120913817732145845893226501 : Int) * 3 * 95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH2)) = N3.frac (32243903531127836258007385027317199421438811368460585865261816066278730619120913817732145845893226501) (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32243903531127836258007385027317199421438811368460585865261816066278730619120913817732145845893226501 : Int) * 95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 = (32243903531127836258007385027317199421438811368460585865261816066278730619120913817732145845893226501 : Int) * 95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH2)) = q11EdgeS004G032082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 1 4 q11EdgeS004G032082P01LogH2 q11EdgeS004G032082P01LogH1 q11EdgeS004G032082P01LogH2_exact hBridge32
theorem q11EdgeS004G032082P01LogH0_exact : hsum (q11EdgeS004G032082P01LogY ^ 2) 0 6 = q11EdgeS004G032082P01LogH0 := by
  have hBridge1 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt2 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge6 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge8 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P01LogH0 = N3.frac (358748736848613255664333259880197399310949348636791509123141980672510908743274534912182020755226456120032436865053449535813876) (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P01LogH1 = N3.frac (32243903531127836258007385027317199421438811368460585865261816066278730619120913817732145845893226501) (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895) := rfl
  have hInt19 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71944937754248030787121 : Int) * (32243903531127836258007385027317199421438811368460585865261816066278730619120913817732145845893226501 : Int) * (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 : Int) = (2319785632500970461771724828414594676936376492083085203064691510067646107896453064277179018234922766405969486088365366693621 : Int) * 3727979836765877772817969 * 95609141364166801505611767672069689824256565394797527532356572500902393341356129479389368685881902895 := rfl
  have hBridge23 : ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH1) = N3.frac (2319785632500970461771724828414594676936376492083085203064691510067646107896453064277179018234922766405969486088365366693621) (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 + (2319785632500970461771724828414594676936376492083085203064691510067646107896453064277179018234922766405969486088365366693621 : Int) * 1) * (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 : Int) = (358748736848613255664333259880197399310949348636791509123141980672510908743274534912182020755226456120032436865053449535813876 : Int) * 1 * 356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH1)) = N3.frac (358748736848613255664333259880197399310949348636791509123141980672510908743274534912182020755226456120032436865053449535813876) (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358748736848613255664333259880197399310949348636791509123141980672510908743274534912182020755226456120032436865053449535813876 : Int) * 356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 = (358748736848613255664333259880197399310949348636791509123141980672510908743274534912182020755226456120032436865053449535813876 : Int) * 356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P01LogY ^ 2) * q11EdgeS004G032082P01LogH1)) = q11EdgeS004G032082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 0 5 q11EdgeS004G032082P01LogH1 q11EdgeS004G032082P01LogH0 q11EdgeS004G032082P01LogH1_exact hBridge32
theorem q11EdgeS004G032082P01LogP0_exact : (q11EdgeS004G032082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P01LogP0 := by
  have hBridge1 : q11EdgeS004G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P01LogP1_exact : (q11EdgeS004G032082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P01LogP1 := by
  have hBridge1 : q11EdgeS004G032082P01LogP1 = N3.frac (71944937754248030787121) (3727979836765877772817969) := rfl
  have hBridge2 : q11EdgeS004G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt4 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge8 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge10 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (71944937754248030787121 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1 * 3727979836765877772817969 := rfl
  have hBridge15 : (q11EdgeS004G032082P01LogP0 * (q11EdgeS004G032082P01LogY ^ 2)) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71944937754248030787121 : Int) * 3727979836765877772817969 = (71944937754248030787121 : Int) * 3727979836765877772817969 := rfl
  have hBridge19 : (q11EdgeS004G032082P01LogP0 * (q11EdgeS004G032082P01LogY ^ 2)) = q11EdgeS004G032082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 0 q11EdgeS004G032082P01LogP0 q11EdgeS004G032082P01LogP1 q11EdgeS004G032082P01LogP0_exact hBridge19
theorem q11EdgeS004G032082P01LogP2_exact : (q11EdgeS004G032082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P01LogP2 := by
  have hBridge1 : q11EdgeS004G032082P01LogP2 = N3.frac (5176074068462623683597053459003827862819468641) (13897833663332940684398523423842780535239209284961) := rfl
  have hBridge2 : q11EdgeS004G032082P01LogP1 = N3.frac (71944937754248030787121) (3727979836765877772817969) := rfl
  have hBridge3 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt4 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge8 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge10 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge9.trans hBridge8
  have hInt11 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13897833663332940684398523423842780535239209284961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71944937754248030787121 : Int) * (71944937754248030787121 : Int) * (13897833663332940684398523423842780535239209284961 : Int) = (5176074068462623683597053459003827862819468641 : Int) * 3727979836765877772817969 * 3727979836765877772817969 := rfl
  have hBridge15 : (q11EdgeS004G032082P01LogP1 * (q11EdgeS004G032082P01LogY ^ 2)) = N3.frac (5176074068462623683597053459003827862819468641) (13897833663332940684398523423842780535239209284961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13897833663332940684398523423842780535239209284961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13897833663332940684398523423842780535239209284961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5176074068462623683597053459003827862819468641 : Int) * 13897833663332940684398523423842780535239209284961 = (5176074068462623683597053459003827862819468641 : Int) * 13897833663332940684398523423842780535239209284961 := rfl
  have hBridge19 : (q11EdgeS004G032082P01LogP1 * (q11EdgeS004G032082P01LogY ^ 2)) = q11EdgeS004G032082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 1 q11EdgeS004G032082P01LogP1 q11EdgeS004G032082P01LogP2 q11EdgeS004G032082P01LogP1_exact hBridge19
theorem q11EdgeS004G032082P01LogP3_exact : (q11EdgeS004G032082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P01LogP3 := by
  have hBridge1 : q11EdgeS004G032082P01LogP3 = N3.frac (372392326666920821117313583320452180064310557445467076331350206172561) (51810843671631257319089762921597645908164355892009814492232724566502264209) := rfl
  have hBridge2 : q11EdgeS004G032082P01LogP2 = N3.frac (5176074068462623683597053459003827862819468641) (13897833663332940684398523423842780535239209284961) := rfl
  have hBridge3 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt4 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge8 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge10 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge9.trans hBridge8
  have hInt11 : (13897833663332940684398523423842780535239209284961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51810843671631257319089762921597645908164355892009814492232724566502264209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5176074068462623683597053459003827862819468641 : Int) * (71944937754248030787121 : Int) * (51810843671631257319089762921597645908164355892009814492232724566502264209 : Int) = (372392326666920821117313583320452180064310557445467076331350206172561 : Int) * 13897833663332940684398523423842780535239209284961 * 3727979836765877772817969 := rfl
  have hBridge15 : (q11EdgeS004G032082P01LogP2 * (q11EdgeS004G032082P01LogY ^ 2)) = N3.frac (372392326666920821117313583320452180064310557445467076331350206172561) (51810843671631257319089762921597645908164355892009814492232724566502264209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51810843671631257319089762921597645908164355892009814492232724566502264209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51810843671631257319089762921597645908164355892009814492232724566502264209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372392326666920821117313583320452180064310557445467076331350206172561 : Int) * 51810843671631257319089762921597645908164355892009814492232724566502264209 = (372392326666920821117313583320452180064310557445467076331350206172561 : Int) * 51810843671631257319089762921597645908164355892009814492232724566502264209 := rfl
  have hBridge19 : (q11EdgeS004G032082P01LogP2 * (q11EdgeS004G032082P01LogY ^ 2)) = q11EdgeS004G032082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 2 q11EdgeS004G032082P01LogP2 q11EdgeS004G032082P01LogP3 q11EdgeS004G032082P01LogP2_exact hBridge19
theorem q11EdgeS004G032082P01LogP4_exact : (q11EdgeS004G032082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P01LogP4 := by
  have hBridge1 : q11EdgeS004G032082P01LogP4 = N3.frac (26791742762211217528032711413343735656612379543338161428078746747835923108413679937582386881) (193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521) := rfl
  have hBridge2 : q11EdgeS004G032082P01LogP3 = N3.frac (372392326666920821117313583320452180064310557445467076331350206172561) (51810843671631257319089762921597645908164355892009814492232724566502264209) := rfl
  have hBridge3 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt4 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge8 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge10 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge9.trans hBridge8
  have hInt11 : (51810843671631257319089762921597645908164355892009814492232724566502264209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372392326666920821117313583320452180064310557445467076331350206172561 : Int) * (71944937754248030787121 : Int) * (193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521 : Int) = (26791742762211217528032711413343735656612379543338161428078746747835923108413679937582386881 : Int) * 51810843671631257319089762921597645908164355892009814492232724566502264209 * 3727979836765877772817969 := rfl
  have hBridge15 : (q11EdgeS004G032082P01LogP3 * (q11EdgeS004G032082P01LogY ^ 2)) = N3.frac (26791742762211217528032711413343735656612379543338161428078746747835923108413679937582386881) (193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26791742762211217528032711413343735656612379543338161428078746747835923108413679937582386881 : Int) * 193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521 = (26791742762211217528032711413343735656612379543338161428078746747835923108413679937582386881 : Int) * 193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521 := rfl
  have hBridge19 : (q11EdgeS004G032082P01LogP3 * (q11EdgeS004G032082P01LogY ^ 2)) = q11EdgeS004G032082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 3 q11EdgeS004G032082P01LogP3 q11EdgeS004G032082P01LogP4 q11EdgeS004G032082P01LogP3_exact hBridge19
theorem q11EdgeS004G032082P01LogP5_exact : (q11EdgeS004G032082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P01LogP5 := by
  have hBridge1 : q11EdgeS004G032082P01LogP5 = N3.frac (1927530265355111245500521775726794132115295451888731091582456145294268755226589359703382907452893930841880374159601) (720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849) := rfl
  have hBridge2 : q11EdgeS004G032082P01LogP4 = N3.frac (26791742762211217528032711413343735656612379543338161428078746747835923108413679937582386881) (193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521) := rfl
  have hBridge3 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt4 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge8 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge10 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge9.trans hBridge8
  have hInt11 : (193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26791742762211217528032711413343735656612379543338161428078746747835923108413679937582386881 : Int) * (71944937754248030787121 : Int) * (720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849 : Int) = (1927530265355111245500521775726794132115295451888731091582456145294268755226589359703382907452893930841880374159601 : Int) * 193149780533670306071942964994080181463144576555146520267387015153338168366376019150281552900771521 * 3727979836765877772817969 := rfl
  have hBridge15 : (q11EdgeS004G032082P01LogP4 * (q11EdgeS004G032082P01LogY ^ 2)) = N3.frac (1927530265355111245500521775726794132115295451888731091582456145294268755226589359703382907452893930841880374159601) (720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1927530265355111245500521775726794132115295451888731091582456145294268755226589359703382907452893930841880374159601 : Int) * 720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849 = (1927530265355111245500521775726794132115295451888731091582456145294268755226589359703382907452893930841880374159601 : Int) * 720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849 := rfl
  have hBridge19 : (q11EdgeS004G032082P01LogP4 * (q11EdgeS004G032082P01LogY ^ 2)) = q11EdgeS004G032082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 4 q11EdgeS004G032082P01LogP4 q11EdgeS004G032082P01LogP5 q11EdgeS004G032082P01LogP4_exact hBridge19
theorem q11EdgeS004G032082P01LogP6_exact : (q11EdgeS004G032082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P01LogP6 := by
  have hBridge1 : q11EdgeS004G032082P01LogP6 = N3.frac (138676044960402668112196029967987765030657101017892540913599714090386047742915834669107567021521470003205463114122759333870681824909298721) (2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681) := rfl
  have hBridge2 : q11EdgeS004G032082P01LogP5 = N3.frac (1927530265355111245500521775726794132115295451888731091582456145294268755226589359703382907452893930841880374159601) (720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849) := rfl
  have hBridge3 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hInt4 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge8 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge10 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge9.trans hBridge8
  have hInt11 : (720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1927530265355111245500521775726794132115295451888731091582456145294268755226589359703382907452893930841880374159601 : Int) * (71944937754248030787121 : Int) * (2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681 : Int) = (138676044960402668112196029967987765030657101017892540913599714090386047742915834669107567021521470003205463114122759333870681824909298721 : Int) * 720058487305277343843558656670268292189925196251936209939550079116046995222986023935161296438366734047730237129222392260849 * 3727979836765877772817969 := rfl
  have hBridge15 : (q11EdgeS004G032082P01LogP5 * (q11EdgeS004G032082P01LogY ^ 2)) = N3.frac (138676044960402668112196029967987765030657101017892540913599714090386047742915834669107567021521470003205463114122759333870681824909298721) (2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138676044960402668112196029967987765030657101017892540913599714090386047742915834669107567021521470003205463114122759333870681824909298721 : Int) * 2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681 = (138676044960402668112196029967987765030657101017892540913599714090386047742915834669107567021521470003205463114122759333870681824909298721 : Int) * 2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681 := rfl
  have hBridge19 : (q11EdgeS004G032082P01LogP5 * (q11EdgeS004G032082P01LogY ^ 2)) = q11EdgeS004G032082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01LogY ^ 2) 5 q11EdgeS004G032082P01LogP5 q11EdgeS004G032082P01LogP6 q11EdgeS004G032082P01LogP5_exact hBridge19
def q11EdgeS004G032082P01LogPositive : QI := ⟨((1216771229253 : Rat) / 1099511627776), ((152096403661 : Rat) / 137438953472)⟩
theorem q11EdgeS004G032082P01LogPositive_exact : logPos q11EdgeS004G032082P01LogArgument q11EdgeS004G032082P01LogK = q11EdgeS004G032082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P01LogArgument q11EdgeS004G032082P01LogK q11EdgeS004G032082P01LogDown q11EdgeS004G032082P01LogUp q11EdgeS004G032082P01LogY q11EdgeS004G032082P01LogH0 q11EdgeS004G032082P01LogP6 q11EdgeS004G032082P01LogPositive
    q11EdgeS004G032082P01LogDown_exact q11EdgeS004G032082P01LogUp_exact q11EdgeS004G032082P01LogY_exact q11EdgeS004G032082P01LogH0_exact q11EdgeS004G032082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P01LogDown = N3.frac (831286092537) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082P01LogUp = N3.frac (415643046269) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082P01LogY = N3.frac (-268225535239) (1930797720313) := rfl
  have hBridge7 : q11EdgeS004G032082P01LogH0 = N3.frac (358748736848613255664333259880197399310949348636791509123141980672510908743274534912182020755226456120032436865053449535813876) (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255) := rfl
  have hBridge8 : q11EdgeS004G032082P01LogP6 = N3.frac (138676044960402668112196029967987765030657101017892540913599714090386047742915834669107567021521470003205463114122759333870681824909298721) (2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (831286092537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831286092536 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1930797720313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930797720312 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-268225535239 : Int) * 1 < (0 : Int) * 1930797720313 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268225535238 rfl
  have hBridge16 : q11EdgeS004G032082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082P01LogY) = N3.frac (268225535239) (1930797720313) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-268225535239) (1930797720313))
  have hInt18 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-268225535239 : Int) * (358748736848613255664333259880197399310949348636791509123141980672510908743274534912182020755226456120032436865053449535813876 : Int) * (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 : Int) = (-96225571957534452615476137153435632447155198831321817542205309327274831671731096968338814378463223199448847608170436716086952989583176364 : Int) * 1930797720313 * 356428951216112285202561535051782804634012972144708423920077289162443262635378081847904841736991533353626467378965084169120255 := rfl
  have hBridge22 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0) = N3.frac (-96225571957534452615476137153435632447155198831321817542205309327274831671731096968338814378463223199448847608170436716086952989583176364) (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-96225571957534452615476137153435632447155198831321817542205309327274831671731096968338814378463223199448847608170436716086952989583176364 : Int) * (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 : Int) = (-192451143915068905230952274306871264894310397662643635084410618654549663343462193936677628756926446398897695216340873432173905979166352728 : Int) * 1 * 688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) = N3.frac (-192451143915068905230952274306871264894310397662643635084410618654549663343462193936677628756926446398897695216340873432173905979166352728) (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5182962968703739189823752986081426249202664404425854197630360774267972582824479552305308009442322303776780323546032221514159494019347671068511385270312717168153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268225535239 : Int) * (138676044960402668112196029967987765030657101017892540913599714090386047742915834669107567021521470003205463114122759333870681824909298721 : Int) * (5182962968703739189823752986081426249202664404425854197630360774267972582824479552305308009442322303776780323546032221514159494019347671068511385270312717168153 : Int) = (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319 : Int) * 1930797720313 * 2684363521966212704792467027297600118182507263078148561459302051864454781203545861753243708364000462492180785663026179459975900452365985923642395681 := rfl
  have hBridge32 : ((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) = N3.frac (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319) (5182962968703739189823752986081426249202664404425854197630360774267972582824479552305308009442322303776780323546032221514159494019347671068511385270312717168153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1930797720313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-268225535239 : Int) * (-268225535239 : Int) * (3727979836765877772817969 : Int) = (71944937754248030787121 : Int) * 1930797720313 * 1930797720313 := rfl
  have hBridge37 : (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) = N3.frac (71944937754248030787121) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082P01LogY ^ 2) = (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogY) := pow_two q11EdgeS004G032082P01LogY
  have hBridge39 : (q11EdgeS004G032082P01LogY ^ 2) = N3.frac (71944937754248030787121) (3727979836765877772817969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3727979836765877772817969 - (71944937754248030787121 : Int) * 1) * (3727979836765877772817969 : Int) = (3656034899011629742030848 : Int) * 1 * 3727979836765877772817969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2)) = N3.frac (3656034899011629742030848) (3727979836765877772817969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5182962968703739189823752986081426249202664404425854197630360774267972582824479552305308009442322303776780323546032221514159494019347671068511385270312717168153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3727979836765877772817969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5082938836467698618911534642161776342170919426757400542846718960050672328522774116421288510087439639819413858185032171192936193467179541591033258300476779134976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3656034899011629742030848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319 : Int) * 3727979836765877772817969 * (5082938836467698618911534642161776342170919426757400542846718960050672328522774116421288510087439639819413858185032171192936193467179541591033258300476779134976 : Int) = (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319 : Int) * 5182962968703739189823752986081426249202664404425854197630360774267972582824479552305308009442322303776780323546032221514159494019347671068511385270312717168153 * (3656034899011629742030848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))) = N3.frac (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319) (5082938836467698618911534642161776342170919426757400542846718960050672328522774116421288510087439639819413858185032171192936193467179541591033258300476779134976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5082938836467698618911534642161776342170919426757400542846718960050672328522774116421288510087439639819413858185032171192936193467179541591033258300476779134976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319 : Int) * (2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488 : Int) = (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319 : Int) * 1 * 5082938836467698618911534642161776342170919426757400542846718960050672328522774116421288510087439639819413858185032171192936193467179541591033258300476779134976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2)))) = N3.frac (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319) (2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G032082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G032082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G032082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((415643046269 : Int) * 1099511627776 - (831286092537 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G032082P01LogUp - q11EdgeS004G032082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (831286092537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (831286092537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (831286092537 : Int) = (1 : Int) * 1099511627776 * (831286092537 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082P01LogUp - q11EdgeS004G032082P01LogDown) / q11EdgeS004G032082P01LogDown) = N3.frac (1) (831286092537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15531202000317968002229689184383205489966698248425390547587196822377054337152920911287270447489398899448209011120931634200638368927493043750379400362567936245760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-192451143915068905230952274306871264894310397662643635084410618654549663343462193936677628756926446398897695216340873432173905979166352728 : Int) * 2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488 - (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319 : Int) * 688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815) * (15531202000317968002229689184383205489966698248425390547587196822377054337152920911287270447489398899448209011120931634200638368927493043750379400362567936245760 : Int) = (-4343259867561889249949674950062325519570214667141888055085036935960479619487196043196963401934253299106054631658023051555699313053936599112177292924078020512217 : Int) * 688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 * 2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) = N3.frac (-4343259867561889249949674950062325519570214667141888055085036935960479619487196043196963401934253299106054631658023051555699313053936599112177292924078020512217) (15531202000317968002229689184383205489966698248425390547587196822377054337152920911287270447489398899448209011120931634200638368927493043750379400362567936245760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15531202000317968002229689184383205489966698248425390547587196822377054337152920911287270447489398899448209011120931634200638368927493043750379400362567936245760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1481170845062062072966545980871506260868711304514445357092590028989510949816982356194235844372692003197499180900662578029693447964429191947019519840485376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4343259867561889249949674950062325519570214667141888055085036935960479619487196043196963401934253299106054631658023051555699313053936599112177292924078020512217 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15531202000317968002229689184383205489966698248425390547587196822377054337152920911287270447489398899448209011120931634200638368927493043750379400362567936245760) * (1481170845062062072966545980871506260868711304514445357092590028989510949816982356194235844372692003197499180900662578029693447964429191947019519840485376000000000000000000000 : Int) = (1639133251847541372067809909971955265273860972140073930865598689415580041552413409630095313667978007504923598071845539234106453135052306964327001504952858688015147400401155959 : Int) * 15531202000317968002229689184383205489966698248425390547587196822377054337152920911287270447489398899448209011120931634200638368927493043750379400362567936245760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) + ((q11EdgeS004G032082P01LogK : Rat) * L2.lo)) = N3.frac (1639133251847541372067809909971955265273860972140073930865598689415580041552413409630095313667978007504923598071845539234106453135052306964327001504952858688015147400401155959) (1481170845062062072966545980871506260868711304514445357092590028989510949816982356194235844372692003197499180900662578029693447964429191947019519840485376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-192451143915068905230952274306871264894310397662643635084410618654549663343462193936677628756926446398897695216340873432173905979166352728 : Int) * 2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488 + (37196456384331634215357457841854402311151368164400318502335989366091167679981407624649809622812661323739868389474448862279046734096165932068363129319 : Int) * 688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815) * (139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840 : Int) = (-39089338803965393047270594786871609313527947750050341997681297388387357745114735943974715778696800633445098939310821941159104442634734251259017383789182240384863 : Int) * 688192206461623089263738695306084081593765698917872595250972428825610352633593932974781394821138307722164286886645244762961554104753239815 * 2541469418233849309455767321080888171085459713378700271423359480025336164261387058210644255043719819909706929092516085596468096733589770795516629150238389567488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) = N3.frac (-39089338803965393047270594786871609313527947750050341997681297388387357745114735943974715778696800633445098939310821941159104442634734251259017383789182240384863) (139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (831286092537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39089338803965393047270594786871609313527947750050341997681297388387357745114735943974715778696800633445098939310821941159104442634734251259017383789182240384863 : Int) * 831286092537 + (1 : Int) * 139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840) * (139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840 : Int) = (-39089338803797242973237400060615751739695167528026012370127798628622162566789193023338964615642111803805643491067082642086120095020251185119412066205226608584543 : Int) * 139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840 * 831286092537 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) + ((q11EdgeS004G032082P01LogUp - q11EdgeS004G032082P01LogDown) / q11EdgeS004G032082P01LogDown)) = N3.frac (-39089338803797242973237400060615751739695167528026012370127798628622162566789193023338964615642111803805643491067082642086120095020251185119412066205226608584543) (139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13330537605558558656698913827843556347818401740630008213833310260905598548352841205748122599354228028777492628105963202267241031679862727523175678564368384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39089338803797242973237400060615751739695167528026012370127798628622162566789193023338964615642111803805643491067082642086120095020251185119412066205226608584543 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840) * (13330537605558558656698913827843556347818401740630008213833310260905598548352841205748122599354228028777492628105963202267241031679862727523175678564368384000000000000000000000 : Int) = (14752199267034114745593363008521906675535131714498271218898417986414968893721566278047781668287196551544710929047627423803335020341301887586035590596899112554635261273727421649 : Int) * 139780818002861712020067202659448849409700284235828514928284771401393489034376288201585434027404590095033881100088384707805745320347437393753414603263111426211840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) + ((q11EdgeS004G032082P01LogUp - q11EdgeS004G032082P01LogDown) / q11EdgeS004G032082P01LogDown)) + ((q11EdgeS004G032082P01LogK : Rat) * L2.hi)) = N3.frac (14752199267034114745593363008521906675535131714498271218898417986414968893721566278047781668287196551544710929047627423803335020341301887586035590596899112554635261273727421649) (13330537605558558656698913827843556347818401740630008213833310260905598548352841205748122599354228028777492628105963202267241031679862727523175678564368384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1481170845062062072966545980871506260868711304514445357092590028989510949816982356194235844372692003197499180900662578029693447964429191947019519840485376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1216771229253 : Int) * 1481170845062062072966545980871506260868711304514445357092590028989510949816982356194235844372692003197499180900662578029693447964429191947019519840485376000000000000000000000 ≤ (1639133251847541372067809909971955265273860972140073930865598689415580041552413409630095313667978007504923598071845539234106453135052306964327001504952858688015147400401155959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788299787288599674039250951809218262031588561967991968958529770398569122203725178752948842923604770529839088370731208948721889398772983166705950514134332759649823872132317184 rfl
  have hInt115 : (1639133251847541372067809909971955265273860972140073930865598689415580041552413409630095313667978007504923598071845539234106453135052306964327001504952858688015147400401155959 : Int) * 1099511627776 < ((1216771229253 : Int)+1) * 1481170845062062072966545980871506260868711304514445357092590028989510949816982356194235844372692003197499180900662578029693447964429191947019519840485376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692871057773462398927295029062287998837122742546453388134060258590941827613257177441287001449087232667660092529931369080971558565656208780313569326351043240350176127867682815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) + ((q11EdgeS004G032082P01LogK : Rat) * L2.lo))) = N3.frac (1216771229253) 1099511627776 := root129_rdn_cert (1216771229253 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13330537605558558656698913827843556347818401740630008213833310260905598548352841205748122599354228028777492628105963202267241031679862727523175678564368384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1216771229288 : Int)-1) * 13330537605558558656698913827843556347818401740630008213833310260905598548352841205748122599354228028777492628105963202267241031679862727523175678564368384000000000000000000000 < (14752199267034114745593363008521906675535131714498271218898417986414968893721566278047781668287196551544710929047627423803335020341301887586035590596899112554635261273727421649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524658675089888739099422915944520696560258842067089163782859408395981955335811895678527312078483942460898058884401505898227890956160275039168746599191649043092480219492122623 rfl
  have hInt119 : (14752199267034114745593363008521906675535131714498271218898417986414968893721566278047781668287196551544710929047627423803335020341301887586035590596899112554635261273727421649 : Int) * 1099511627776 ≤ (1216771229288 : Int) * 13330537605558558656698913827843556347818401740630008213833310260905598548352841205748122599354228028777492628105963202267241031679862727523175678564368384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12805878930468669917599490911899035651258142898562919050050450852509616593017029310069595287275744086316594569221561696369013140723702452484006931965176734956907519780507877376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) + ((q11EdgeS004G032082P01LogUp - q11EdgeS004G032082P01LogDown) / q11EdgeS004G032082P01LogDown)) + ((q11EdgeS004G032082P01LogK : Rat) * L2.hi))) = N3.frac (1216771229288) 1099511627776 := root129_rup_cert (1216771229288 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082P01LogPositive.lo = N3.frac (1216771229253) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G032082P01LogPositive.hi = N3.frac (152096403661) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1216771229253 : Int) * 1099511627776 = (1216771229253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) + ((q11EdgeS004G032082P01LogK : Rat) * L2.lo))) = q11EdgeS004G032082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1216771229288 : Int) * 137438953472 = (152096403661 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082P01LogY * q11EdgeS004G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P01LogY) * q11EdgeS004G032082P01LogP6) / ((1 : Rat) - (q11EdgeS004G032082P01LogY ^ 2))))) + ((q11EdgeS004G032082P01LogUp - q11EdgeS004G032082P01LogDown) / q11EdgeS004G032082P01LogDown)) + ((q11EdgeS004G032082P01LogK : Rat) * L2.hi))) = q11EdgeS004G032082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082P01LogValue : QI := ⟨((1216771229253 : Rat) / 1099511627776), ((152096403661 : Rat) / 137438953472)⟩
theorem q11EdgeS004G032082P01LogValue_exact : logI q11EdgeS004G032082P01LogArgument = q11EdgeS004G032082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P01LogArgument q11EdgeS004G032082P01LogK q11EdgeS004G032082P01LogPositive q11EdgeS004G032082P01LogValue q11EdgeS004G032082P01LogK_exact q11EdgeS004G032082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P01LogArgument = N3.frac (123671910037666944323502831465383277139409) (40894074956999397100985452991698506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40894074956999397100985452991698506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40894074956999397100985452991698506249999 rfl
  have hInt7 : (0 : Int) * 40894074956999397100985452991698506250000 < (123671910037666944323502831465383277139409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123671910037666944323502831465383277139408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P01LogPositive.lo = N3.frac (1216771229253) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082P01LogPositive.hi = N3.frac (152096403661) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G032082P01LogValue.lo = N3.frac (1216771229253) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082P01LogValue.hi = N3.frac (152096403661) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1216771229253 : Int) * 1099511627776 = (1216771229253 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082P01LogPositive.lo = q11EdgeS004G032082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (152096403661 : Int) * 137438953472 = (152096403661 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G032082P01LogPositive.hi = q11EdgeS004G032082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P01AtanMagnitude : Rat := ((41894473872559159121 : Rat) / 27726694543750000000)
def q11EdgeS004G032082P01AtanReduced : Rat := ((27726694543750000000 : Rat) / 41894473872559159121)
def q11EdgeS004G032082P01AtanRatio : Rat := ((-14776643442677477363 : Rat) / 250757979121486636484)
def q11EdgeS004G032082P01AtanDown : Rat := ((-64791921445 : Rat) / 1099511627776)
def q11EdgeS004G032082P01AtanUp : Rat := ((-16197980361 : Rat) / 274877906944)
def q11EdgeS004G032082P01AtanIndex : Nat := 3
theorem q11EdgeS004G032082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P01AtanArgument = q11EdgeS004G032082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P01AtanArgument = N3.frac (41894473872559159121) (27726694543750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27726694543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27726694543749999999 rfl
  have hInt5 : (0 : Int) * 27726694543750000000 ≤ (41894473872559159121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41894473872559159121 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P01AtanMagnitude = N3.frac (41894473872559159121) (27726694543750000000) := rfl
  have hInt8 : (27726694543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27726694543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41894473872559159121 : Int) * 27726694543750000000 = (41894473872559159121 : Int) * 27726694543750000000 := rfl
  have hBridge11 : q11EdgeS004G032082P01AtanArgument = q11EdgeS004G032082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P01AtanMagnitude = q11EdgeS004G032082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P01AtanMagnitude = N3.frac (41894473872559159121) (27726694543750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27726694543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27726694543749999999 rfl
  have hInt5 : (1 : Int) * 27726694543750000000 < (41894473872559159121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14167779328809159120 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27726694543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27726694543750000000 * (41894473872559159121 : Int) = (27726694543750000000 : Int) * 1 * (41894473872559159121 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082P01AtanMagnitude) = N3.frac (27726694543750000000) (41894473872559159121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082P01AtanReduced = N3.frac (27726694543750000000) (41894473872559159121) := rfl
  have hInt14 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27726694543750000000 : Int) * 41894473872559159121 = (27726694543750000000 : Int) * 41894473872559159121 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082P01AtanMagnitude) = q11EdgeS004G032082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082P01AtanIndex_exact : atIdx q11EdgeS004G032082P01AtanReduced = q11EdgeS004G032082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P01AtanReduced = N3.frac (27726694543750000000) (41894473872559159121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (41894473872559159121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41894473872559159120 rfl
  have hInt12 : (1 : Int) * 41894473872559159121 ≤ (27726694543750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179919082477440840879 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (41894473872559159121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41894473872559159120 rfl
  have hInt24 : (3 : Int) * 41894473872559159121 ≤ (27726694543750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96130134732322522637 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (41894473872559159121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41894473872559159120 rfl
  have hInt36 : (5 : Int) * 41894473872559159121 ≤ (27726694543750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12341186987204204395 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G032082P01AtanIndex]
theorem q11EdgeS004G032082P01AtanRatio_exact : (q11EdgeS004G032082P01AtanReduced - (q11EdgeS004G032082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P01AtanReduced * ((q11EdgeS004G032082P01AtanIndex : Rat) / 4)) = q11EdgeS004G032082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P01AtanReduced = N3.frac (27726694543750000000) (41894473872559159121) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G032082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G032082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167577895490236636484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27726694543750000000 : Int) * 4 - (3 : Int) * 41894473872559159121) * (167577895490236636484 : Int) = (-14776643442677477363 : Int) * 41894473872559159121 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082P01AtanReduced - ((q11EdgeS004G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14776643442677477363) (167577895490236636484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27726694543750000000 : Int) * (3 : Int) * (41894473872559159121 : Int) = (20795020907812500000 : Int) * 41894473872559159121 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082P01AtanReduced * ((q11EdgeS004G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (20795020907812500000) (41894473872559159121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 41894473872559159121 + (20795020907812500000 : Int) * 1) * (41894473872559159121 : Int) = (62689494780371659121 : Int) * 1 * 41894473872559159121 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P01AtanReduced * ((q11EdgeS004G032082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (62689494780371659121) (41894473872559159121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (167577895490236636484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (41894473872559159121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250757979121486636484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62689494780371659121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-14776643442677477363 : Int) * 41894473872559159121 * (250757979121486636484 : Int) = (-14776643442677477363 : Int) * 167577895490236636484 * (62689494780371659121 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P01AtanReduced - ((q11EdgeS004G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P01AtanReduced * ((q11EdgeS004G032082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-14776643442677477363) (250757979121486636484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P01AtanRatio = N3.frac (-14776643442677477363) (250757979121486636484) := rfl
  have hInt35 : (250757979121486636484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (250757979121486636484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-14776643442677477363 : Int) * 250757979121486636484 = (-14776643442677477363 : Int) * 250757979121486636484 := rfl
  have hBridge38 : ((q11EdgeS004G032082P01AtanReduced - ((q11EdgeS004G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P01AtanReduced * ((q11EdgeS004G032082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P01AtanDown_exact : rdn q11EdgeS004G032082P01AtanRatio = q11EdgeS004G032082P01AtanDown := by
  have hBridge1 : q11EdgeS004G032082P01AtanRatio = N3.frac (-14776643442677477363) (250757979121486636484) := rfl
  have hInt2 : 0 < (250757979121486636484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-64791921445 : Int) * 250757979121486636484 ≤ (-14776643442677477363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222442579523076964692 rfl
  have hInt4 : (-14776643442677477363 : Int) * 1099511627776 < ((-64791921445 : Int)+1) * 250757979121486636484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28315399598409671791 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P01AtanRatio) = N3.frac (-64791921445) 1099511627776 := root129_rdn_cert (-64791921445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64791921445 : Int) * 1099511627776 = (-64791921445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P01AtanRatio) = q11EdgeS004G032082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P01AtanUp_exact : rup q11EdgeS004G032082P01AtanRatio = q11EdgeS004G032082P01AtanUp := by
  have hBridge1 : q11EdgeS004G032082P01AtanRatio = N3.frac (-14776643442677477363) (250757979121486636484) := rfl
  have hInt2 : 0 < (250757979121486636484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-64791921444 : Int)-1) * 250757979121486636484 < (-14776643442677477363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222442579523076964691 rfl
  have hInt4 : (-14776643442677477363 : Int) * 1099511627776 ≤ (-64791921444 : Int) * 250757979121486636484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28315399598409671792 rfl
  have hBridge5 : (rup q11EdgeS004G032082P01AtanRatio) = N3.frac (-64791921444) 1099511627776 := root129_rup_cert (-64791921444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P01AtanUp = N3.frac (-16197980361) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64791921444 : Int) * 274877906944 = (-16197980361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P01AtanRatio) = q11EdgeS004G032082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P01AtanH0 : Rat := ((1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G032082P01AtanH1 : Rat := ((492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G032082P01AtanH2 : Rat := ((1221396185027012716600060083401685213340094971371434038048475108738963294893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G032082P01AtanH3 : Rat := ((144298992562208198273795573525564681937457491429199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G032082P01AtanH4 : Rat := ((13260402078000105463775711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P01AtanP1 : Rat := ((4197993084535050888025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082P01AtanP2 : Rat := ((17623145937804110911320296290976341088400625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082P01AtanP3 : Rat := ((73981844774653631636307802099947048052423861464891549433215015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082P01AtanP4 : Rat := ((310575272745141535849109888129616107836103667732115567161170556363261817040920500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082P01AtanP5 : Rat := ((1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082P01AtanP6 : Rat := ((5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082P01AtanH6_exact : hsum (-q11EdgeS004G032082P01AtanDown ^ 2) 6 0 = q11EdgeS004G032082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge8 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (-4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P01AtanH5_exact : hsum (-q11EdgeS004G032082P01AtanDown ^ 2) 5 1 = q11EdgeS004G032082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge8 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (-4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4197993084535050888025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH6)) = q11EdgeS004G032082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P01AtanDown ^ 2) 5 0 q11EdgeS004G032082P01AtanH6 q11EdgeS004G032082P01AtanH5 q11EdgeS004G032082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a1eee68e5a8b9e2 : q11EdgeS004G032082P01AtanH4 = N3.frac (13260402078000105463775711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanH4_exact : hsum (-q11EdgeS004G032082P01AtanDown ^ 2) 4 2 = q11EdgeS004G032082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge8 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (-4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P01AtanH4 = N3.frac (13260402078000105463775711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a1eee68e5a8b9e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4197993084535050888025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4197993084535050888025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH5) = N3.frac (-4197993084535050888025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4197993084535050888025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260402078000105463775711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH5)) = N3.frac (13260402078000105463775711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260402078000105463775711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260402078000105463775711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH5)) = q11EdgeS004G032082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P01AtanDown ^ 2) 4 1 q11EdgeS004G032082P01AtanH5 q11EdgeS004G032082P01AtanH4 q11EdgeS004G032082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9dd4f52548691c5 : q11EdgeS004G032082P01AtanH3 = N3.frac (144298992562208198273795573525564681937457491429199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanH3_exact : hsum (-q11EdgeS004G032082P01AtanDown ^ 2) 3 3 = q11EdgeS004G032082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge8 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (-4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P01AtanH3 = N3.frac (144298992562208198273795573525564681937457491429199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9dd4f52548691c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P01AtanH4 = N3.frac (13260402078000105463775711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a1eee68e5a8b9e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4197993084535050888025 : Int) * (13260402078000105463775711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-55667076221598661195603559049619572639975760775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH4) = N3.frac (-55667076221598661195603559049619572639975760775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-55667076221598661195603559049619572639975760775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144298992562208198273795573525564681937457491429199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH4)) = N3.frac (144298992562208198273795573525564681937457491429199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144298992562208198273795573525564681937457491429199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144298992562208198273795573525564681937457491429199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH4)) = q11EdgeS004G032082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P01AtanDown ^ 2) 3 2 q11EdgeS004G032082P01AtanH4 q11EdgeS004G032082P01AtanH3 q11EdgeS004G032082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f41149b5524d44d : q11EdgeS004G032082P01AtanH2 = N3.frac (1221396185027012716600060083401685213340094971371434038048475108738963294893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanH2_exact : hsum (-q11EdgeS004G032082P01AtanDown ^ 2) 2 4 = q11EdgeS004G032082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge8 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (-4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P01AtanH2 = N3.frac (1221396185027012716600060083401685213340094971371434038048475108738963294893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f41149b5524d44d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P01AtanH3 = N3.frac (144298992562208198273795573525564681937457491429199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9dd4f52548691c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4197993084535050888025 : Int) * (144298992562208198273795573525564681937457491429199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-605766172881524760233016922631463625670273832673979985959597751364441975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH3) = N3.frac (-605766172881524760233016922631463625670273832673979985959597751364441975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-605766172881524760233016922631463625670273832673979985959597751364441975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221396185027012716600060083401685213340094971371434038048475108738963294893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH3)) = N3.frac (1221396185027012716600060083401685213340094971371434038048475108738963294893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221396185027012716600060083401685213340094971371434038048475108738963294893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221396185027012716600060083401685213340094971371434038048475108738963294893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH3)) = q11EdgeS004G032082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P01AtanDown ^ 2) 2 3 q11EdgeS004G032082P01AtanH3 q11EdgeS004G032082P01AtanH2 q11EdgeS004G032082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ec59d8c4c9dd96c : q11EdgeS004G032082P01AtanH1 = N3.frac (492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanH1_exact : hsum (-q11EdgeS004G032082P01AtanDown ^ 2) 1 5 = q11EdgeS004G032082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge8 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (-4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P01AtanH1 = N3.frac (492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ec59d8c4c9dd96c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P01AtanH2 = N3.frac (1221396185027012716600060083401685213340094971371434038048475108738963294893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f41149b5524d44d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4197993084535050888025 : Int) * (1221396185027012716600060083401685213340094971371434038048475108738963294893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1025482547644178570179230917346913505187842093179917495531962819481572823643711453772475919471265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH2) = N3.frac (-1025482547644178570179230917346913505187842093179917495531962819481572823643711453772475919471265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1025482547644178570179230917346913505187842093179917495531962819481572823643711453772475919471265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH2)) = N3.frac (492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH2)) = q11EdgeS004G032082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P01AtanDown ^ 2) 1 4 q11EdgeS004G032082P01AtanH2 q11EdgeS004G032082P01AtanH1 q11EdgeS004G032082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_112a695f9ec297e3 : q11EdgeS004G032082P01AtanH0 = N3.frac (1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanH0_exact : hsum (-q11EdgeS004G032082P01AtanDown ^ 2) 0 6 = q11EdgeS004G032082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge8 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (-4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P01AtanH0 = N3.frac (1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_112a695f9ec297e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P01AtanH1 = N3.frac (492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ec59d8c4c9dd96c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4197993084535050888025 : Int) * (492387522750086050463070783207819624968036902571206872362234648587451183831684255601531766162877791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2067039415416206281548709576754321105359068786513878874671626440408686917113162692867398797249076836190891852864100352775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH1) = N3.frac (-2067039415416206281548709576754321105359068786513878874671626440408686917113162692867398797249076836190891852864100352775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2067039415416206281548709576754321105359068786513878874671626440408686917113162692867398797249076836190891852864100352775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH1)) = N3.frac (1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P01AtanDown ^ 2)) * q11EdgeS004G032082P01AtanH1)) = q11EdgeS004G032082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P01AtanDown ^ 2) 0 5 q11EdgeS004G032082P01AtanH1 q11EdgeS004G032082P01AtanH0 q11EdgeS004G032082P01AtanH1_exact hBridge33
theorem q11EdgeS004G032082P01AtanP0_exact : (q11EdgeS004G032082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_18eee47f89d3583a : q11EdgeS004G032082P01AtanP1 = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanP1_exact : (q11EdgeS004G032082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P01AtanP1 = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18eee47f89d3583a
  have hBridge2 : q11EdgeS004G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge10 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4197993084535050888025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P01AtanP0 * (q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4197993084535050888025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4197993084535050888025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P01AtanP0 * (q11EdgeS004G032082P01AtanDown ^ 2)) = q11EdgeS004G032082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01AtanDown ^ 2) 0 q11EdgeS004G032082P01AtanP0 q11EdgeS004G032082P01AtanP1 q11EdgeS004G032082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_83be7d85057cf508 : q11EdgeS004G032082P01AtanP2 = N3.frac (17623145937804110911320296290976341088400625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanP2_exact : (q11EdgeS004G032082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P01AtanP2 = N3.frac (17623145937804110911320296290976341088400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83be7d85057cf508
  have hBridge2 : q11EdgeS004G032082P01AtanP1 = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18eee47f89d3583a
  have hBridge3 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge10 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4197993084535050888025 : Int) * (4197993084535050888025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17623145937804110911320296290976341088400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P01AtanP1 * (q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (17623145937804110911320296290976341088400625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17623145937804110911320296290976341088400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17623145937804110911320296290976341088400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P01AtanP1 * (q11EdgeS004G032082P01AtanDown ^ 2)) = q11EdgeS004G032082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01AtanDown ^ 2) 1 q11EdgeS004G032082P01AtanP1 q11EdgeS004G032082P01AtanP2 q11EdgeS004G032082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7415a65b6f14e7e2 : q11EdgeS004G032082P01AtanP3 = N3.frac (73981844774653631636307802099947048052423861464891549433215015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanP3_exact : (q11EdgeS004G032082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P01AtanP3 = N3.frac (73981844774653631636307802099947048052423861464891549433215015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7415a65b6f14e7e2
  have hBridge2 : q11EdgeS004G032082P01AtanP2 = N3.frac (17623145937804110911320296290976341088400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83be7d85057cf508
  have hBridge3 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge10 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17623145937804110911320296290976341088400625 : Int) * (4197993084535050888025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (73981844774653631636307802099947048052423861464891549433215015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P01AtanP2 * (q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (73981844774653631636307802099947048052423861464891549433215015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73981844774653631636307802099947048052423861464891549433215015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (73981844774653631636307802099947048052423861464891549433215015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P01AtanP2 * (q11EdgeS004G032082P01AtanDown ^ 2)) = q11EdgeS004G032082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01AtanDown ^ 2) 2 q11EdgeS004G032082P01AtanP2 q11EdgeS004G032082P01AtanP3 q11EdgeS004G032082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3d8327501360d066 : q11EdgeS004G032082P01AtanP4 = N3.frac (310575272745141535849109888129616107836103667732115567161170556363261817040920500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanP4_exact : (q11EdgeS004G032082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P01AtanP4 = N3.frac (310575272745141535849109888129616107836103667732115567161170556363261817040920500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d8327501360d066
  have hBridge2 : q11EdgeS004G032082P01AtanP3 = N3.frac (73981844774653631636307802099947048052423861464891549433215015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7415a65b6f14e7e2
  have hBridge3 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge10 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73981844774653631636307802099947048052423861464891549433215015625 : Int) * (4197993084535050888025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (310575272745141535849109888129616107836103667732115567161170556363261817040920500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P01AtanP3 * (q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (310575272745141535849109888129616107836103667732115567161170556363261817040920500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310575272745141535849109888129616107836103667732115567161170556363261817040920500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (310575272745141535849109888129616107836103667732115567161170556363261817040920500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P01AtanP3 * (q11EdgeS004G032082P01AtanDown ^ 2)) = q11EdgeS004G032082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01AtanDown ^ 2) 3 q11EdgeS004G032082P01AtanP3 q11EdgeS004G032082P01AtanP4 q11EdgeS004G032082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_910d03e215692e42 : q11EdgeS004G032082P01AtanP5 = N3.frac (1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanP5_exact : (q11EdgeS004G032082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P01AtanP5 = N3.frac (1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_910d03e215692e42
  have hBridge2 : q11EdgeS004G032082P01AtanP4 = N3.frac (310575272745141535849109888129616107836103667732115567161170556363261817040920500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d8327501360d066
  have hBridge3 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge10 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310575272745141535849109888129616107836103667732115567161170556363261817040920500390625 : Int) * (4197993084535050888025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P01AtanP4 * (q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P01AtanP4 * (q11EdgeS004G032082P01AtanDown ^ 2)) = q11EdgeS004G032082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01AtanDown ^ 2) 4 q11EdgeS004G032082P01AtanP4 q11EdgeS004G032082P01AtanP5 q11EdgeS004G032082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1af09636db675d68 : q11EdgeS004G032082P01AtanP6 = N3.frac (5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanP6_exact : (q11EdgeS004G032082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P01AtanP6 = N3.frac (5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1af09636db675d68
  have hBridge2 : q11EdgeS004G032082P01AtanP5 = N3.frac (1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_910d03e215692e42
  have hBridge3 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64791921445 : Int) * (-64791921445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4197993084535050888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P01AtanDown ^ 2) = (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanDown) := pow_two q11EdgeS004G032082P01AtanDown
  have hBridge10 : (q11EdgeS004G032082P01AtanDown ^ 2) = N3.frac (4197993084535050888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1303792847211691437576595936184520734320520907446506544207359480978916134099704155326982639934931265634765625 : Int) * (4197993084535050888025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P01AtanP5 * (q11EdgeS004G032082P01AtanDown ^ 2)) = N3.frac (5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P01AtanP5 * (q11EdgeS004G032082P01AtanDown ^ 2)) = q11EdgeS004G032082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P01AtanDown ^ 2) 5 q11EdgeS004G032082P01AtanP5 q11EdgeS004G032082P01AtanP6 q11EdgeS004G032082P01AtanP5_exact hBridge19
def q11EdgeS004G032082P01AtanSeries : QI := ⟨((-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505 : Rat) / (9009 * 2 ^ 520)), ((-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G032082P01AtanShifted : QI := ⟨((8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G032082P01AtanPositive : QI := ⟨((14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G032082P01AtanValue : QI := ⟨((542144477635 : Rat) / 549755813888), ((135536119409 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_680d1ef2e5a60619 : q11EdgeS004G032082P01AtanSeries.lo = N3.frac (-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_023ec43f9bd00516 : q11EdgeS004G032082P01AtanSeries.hi = N3.frac (-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanSeries_exact : atser q11EdgeS004G032082P01AtanRatio = q11EdgeS004G032082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P01AtanRatio q11EdgeS004G032082P01AtanDown q11EdgeS004G032082P01AtanUp q11EdgeS004G032082P01AtanH0 q11EdgeS004G032082P01AtanP6 q11EdgeS004G032082P01AtanSeries
    q11EdgeS004G032082P01AtanDown_exact q11EdgeS004G032082P01AtanUp_exact q11EdgeS004G032082P01AtanH0_exact q11EdgeS004G032082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P01AtanDown = N3.frac (-64791921445) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082P01AtanUp = N3.frac (-16197980361) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G032082P01AtanH0 = N3.frac (1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_112a695f9ec297e3
  have hBridge7 : q11EdgeS004G032082P01AtanP6 = N3.frac (5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1af09636db675d68
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-64791921445 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64791921444 rfl
  have hBridge11 : q11EdgeS004G032082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-64791921445 : Int) * (1787432126098811446350003276621332907805127045644138015516975307642260115140557785185476831025886440348890006324249912556793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-115811161902463525539776244274342006773703218909619919726114055196762025542443675151220599590696773004575959682706353532927851157125885 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanH0) = N3.frac (-115811161902463525539776244274342006773703218909619919726114055196762025542443675151220599590696773004575959682706353532927851157125885) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G032082P01AtanDown) = N3.frac (64791921445) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64791921445) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64791921445 : Int) * (5473313356260944859589826109202769900144282257895058379053067524713441090804746784360781573232388258891056765606156012968994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (354626489022728438264020568188675858946558830219443853549295384547513871291056265485420114231676414799809672770189838200701469580040283203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G032082P01AtanDown) * q11EdgeS004G032082P01AtanP6) = N3.frac (354626489022728438264020568188675858946558830219443853549295384547513871291056265485420114231676414799809672770189838200701469580040283203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (354626489022728438264020568188675858946558830219443853549295384547513871291056265485420114231676414799809672770189838200701469580040283203125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (354626489022728438264020568188675858946558830219443853549295384547513871291056265485420114231676414799809672770189838200701469580040283203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G032082P01AtanDown) * q11EdgeS004G032082P01AtanP6) / (13 : Rat)) = N3.frac (354626489022728438264020568188675858946558830219443853549295384547513871291056265485420114231676414799809672770189838200701469580040283203125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-115811161902463525539776244274342006773703218909619919726114055196762025542443675151220599590696773004575959682706353532927851157125885 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (354626489022728438264020568188675858946558830219443853549295384547513871291056265485420114231676414799809672770189838200701469580040283203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanH0) - (((-q11EdgeS004G032082P01AtanDown) * q11EdgeS004G032082P01AtanP6) / (13 : Rat))) = N3.frac (-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-115811161902463525539776244274342006773703218909619919726114055196762025542443675151220599590696773004575959682706353532927851157125885 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (354626489022728438264020568188675858946558830219443853549295384547513871291056265485420114231676414799809672770189838200701469580040283203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1820092349704956803948629827027101486030376615045378499026455337200505160041767232331678069965448823215083613507655166301916301121016228960289282726029486789255 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanH0) + (((-q11EdgeS004G032082P01AtanDown) * q11EdgeS004G032082P01AtanP6) / (13 : Rat))) = N3.frac (-1820092349704956803948629827027101486030376615045378499026455337200505160041767232331678069965448823215083613507655166301916301121016228960289282726029486789255) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16197980361 : Int) * 1099511627776 - (-64791921445 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G032082P01AtanUp - q11EdgeS004G032082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1820092349704956803948629827027101486030376615045378499026455337200505160041767232331678069965448823215083613507655166301916301121016228960289282726029486789255 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanH0) + (((-q11EdgeS004G032082P01AtanDown) * q11EdgeS004G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P01AtanUp - q11EdgeS004G032082P01AtanDown)) = N3.frac (-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G032082P01AtanSeries.lo = N3.frac (-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_680d1ef2e5a60619
  have hBridge53 : q11EdgeS004G032082P01AtanSeries.hi = N3.frac (-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_023ec43f9bd00516
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanH0) - (((-q11EdgeS004G032082P01AtanDown) * q11EdgeS004G032082P01AtanP6) / (13 : Rat))) = q11EdgeS004G032082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G032082P01AtanDown * q11EdgeS004G032082P01AtanH0) + (((-q11EdgeS004G032082P01AtanDown) * q11EdgeS004G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P01AtanUp - q11EdgeS004G032082P01AtanDown)) = q11EdgeS004G032082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cef384d8df2531e8 : q11EdgeS004G032082P01AtanShifted.lo = N3.frac (8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2db162650876f24f : q11EdgeS004G032082P01AtanShifted.hi = N3.frac (8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanShifted_exact : atanS q11EdgeS004G032082P01AtanReduced = q11EdgeS004G032082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P01AtanReduced q11EdgeS004G032082P01AtanRatio q11EdgeS004G032082P01AtanIndex q11EdgeS004G032082P01AtanSeries q11EdgeS004G032082P01AtanShifted
    q11EdgeS004G032082P01AtanIndex_exact q11EdgeS004G032082P01AtanRatio_exact q11EdgeS004G032082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P01AtanSeries.lo = N3.frac (-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_680d1ef2e5a60619
  have hBridge9 : q11EdgeS004G032082P01AtanSeries.hi = N3.frac (-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_023ec43f9bd00516
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1820092349704957295460943612528716919962884124550118998956994021349686179365170215185903679369432786007361938611166078838122760604131975132526120661862006320505 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G032082P01AtanSeries.lo) = N3.frac (8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1820092349676832971258833053014584676587169979796889378359186612102415014992502258336650801493784985532584614339476285479443548855351138147394574563705118593671 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G032082P01AtanSeries.hi) = N3.frac (8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P01AtanShifted.lo = N3.frac (8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cef384d8df2531e8
  have hBridge21 : q11EdgeS004G032082P01AtanShifted.hi = N3.frac (8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2db162650876f24f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G032082P01AtanSeries.lo) = q11EdgeS004G032082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G032082P01AtanSeries.hi) = q11EdgeS004G032082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e7acc7df2ec8f344 : q11EdgeS004G032082P01AtanPositive.lo = N3.frac (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2412242951afacd3 : q11EdgeS004G032082P01AtanPositive.hi = N3.frac (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P01AtanPositive_exact : atanP q11EdgeS004G032082P01AtanMagnitude = q11EdgeS004G032082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P01AtanMagnitude q11EdgeS004G032082P01AtanReduced q11EdgeS004G032082P01AtanShifted q11EdgeS004G032082P01AtanPositive
    q11EdgeS004G032082P01AtanReduced_exact q11EdgeS004G032082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P01AtanMagnitude = N3.frac (41894473872559159121) (27726694543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27726694543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27726694543749999999 rfl
  have hInt7 : (1 : Int) * 27726694543750000000 < (41894473872559159121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14167779328809159120 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082P01AtanShifted.lo = N3.frac (8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cef384d8df2531e8
  have hBridge24 : q11EdgeS004G032082P01AtanShifted.hi = N3.frac (8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2db162650876f24f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8620528459124583861717786241712576853355154689335722654366995559912713229298506456247120002769397499543763805830778917865832638108714135275231261752855540679646435612683076301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P01AtanShifted.hi) = N3.frac (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8620528459111173138874123483565246295132932305406140174725559183075570912676113173594668412638943177605457286239900757674499609800110961776047720410548635243660994542871575859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P01AtanShifted.lo) = N3.frac (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082P01AtanPositive.lo = N3.frac (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7acc7df2ec8f344
  have hBridge46 : q11EdgeS004G032082P01AtanPositive.hi = N3.frac (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2412242951afacd3
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P01AtanShifted.hi) = q11EdgeS004G032082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P01AtanShifted.lo) = q11EdgeS004G032082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082P01AtanValue_exact : atanI q11EdgeS004G032082P01AtanArgument = q11EdgeS004G032082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P01AtanArgument q11EdgeS004G032082P01AtanMagnitude q11EdgeS004G032082P01AtanPositive q11EdgeS004G032082P01AtanValue
    q11EdgeS004G032082P01AtanMagnitude_exact q11EdgeS004G032082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P01AtanArgument = N3.frac (41894473872559159121) (27726694543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27726694543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27726694543749999999 rfl
  have hInt7 : (0 : Int) * 27726694543750000000 ≤ (41894473872559159121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41894473872559159121 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P01AtanPositive.lo = N3.frac (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7acc7df2ec8f344
  have hBridge10 : q11EdgeS004G032082P01AtanPositive.hi = N3.frac (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2412242951afacd3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1084288955270 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3319099697059613637066987543083888557113730779543430356682513533422231689725640959416799380901048139173619988644527740846792658515883674766617852151492587343018649228970819584 rfl
  have hInt13 : (14540844519335913068255182386152821603574278124596203903520786766759903924886195196361485944930489851942913020167074176544396577351017960131872510225759403463838484119462935859 : Int) * 1099511627776 < ((1084288955270 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11425888296208557416407425446276031824046133316857554987544972434166802996179215573054890749980987136712549080008066599014226473595057078242100500374851604656981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P01AtanPositive.lo) = N3.frac (1084288955270) 1099511627776 := root129_rdn_cert (1084288955270 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1084288955272 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3319357488341298110233115079266725098118343366862739204965052466701831453185984696859385402229236749707035857379869931684316373661550807813853402307359099177612876039151681535 rfl
  have hInt17 : (14540844519349323791172570084266493017063872573472585985068022464079051168229725908851882708490468456543577990412362513115160451002884105330361147228621012664867516951906157261 : Int) * 1099511627776 ≤ (1084288955272 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11425630504926872943241297910093195283041520729538246139262433500887203232718871835612304728652798526179133211272724408176702758449389945194864950218985092822387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G032082P01AtanPositive.hi) = N3.frac (1084288955272) 1099511627776 := root129_rup_cert (1084288955272 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P01AtanValue.lo = N3.frac (542144477635) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G032082P01AtanValue.hi = N3.frac (135536119409) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084288955270 : Int) * 549755813888 = (542144477635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P01AtanPositive.lo) = q11EdgeS004G032082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1084288955272 : Int) * 137438953472 = (135536119409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P01AtanPositive.hi) = q11EdgeS004G032082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P01 : EV := ⟨⟨((82109890271 : Rat) / 274877906944), ((41054945139 : Rat) / 137438953472)⟩, ⟨((1216771229253 : Rat) / 2199023255552), ((152096403661 : Rat) / 274877906944)⟩, ⟨((542144477635 : Rat) / 549755813888), ((135536119409 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G032082P01AtU_exact : edge q11EdgeS004G032082P01U q11EdgeS004G032082Y = q11EdgeS004G032082P01 := by
  refine q11Edge082_exact q11EdgeS004G032082P01U q11EdgeS004G032082Y q11EdgeS004G032082P01LogArgument q11EdgeS004G032082P01AtanArgument q11EdgeS004G032082P01LogValue q11EdgeS004G032082P01AtanValue q11EdgeS004G032082P01
    q11EdgeS004G032082P01LogArgument_exact q11EdgeS004G032082P01AtanArgument_exact q11EdgeS004G032082P01LogValue_exact q11EdgeS004G032082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P01U = N3.frac (293261317107914113847) (202222834904961702500) := rfl
  have hBridge5 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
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
  have hInt17 : 0 < (202222834904961702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202222834904961702499 rfl
  have hInt18 : (0 : Int) * 202222834904961702500 ≤ (293261317107914113847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293261317107914113847 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P01LogValue.lo = N3.frac (1216771229253) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082P01LogValue.hi = N3.frac (152096403661) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1216771229253 : Int) * (2199023255552 : Int) = (1216771229253 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.lo) = N3.frac (1216771229253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (152096403661 : Int) * (274877906944 : Int) = (152096403661 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.hi) = N3.frac (152096403661) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P01AtanValue.lo = N3.frac (542144477635) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G032082P01AtanValue.hi = N3.frac (135536119409) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1216771229253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-982252026299 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.lo) - (1 : Rat)) = N3.frac (-982252026299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (293261317107914113847 : Int) * (-982252026299 : Int) * (444692716759663503549430497280000 : Int) = (-288056522964362232775476724062253 : Int) * 202222834904961702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.lo) - (1 : Rat))) = N3.frac (-288056522964362232775476724062253) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (542144477635 : Int) * (1389664739873948448591970304 : Int) = (1315289003872072985352734375 : Int) * 80889133961984681 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P01AtanValue.lo) = N3.frac (1315289003872072985352734375) (1389664739873948448591970304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-288056522964362232775476724062253 : Int) * 1389664739873948448591970304 + (1315289003872072985352734375 : Int) * 444692716759663503549430497280000) * (444692716759663503549430497280000 : Int) = (132835958274701122537398275937747 : Int) * 444692716759663503549430497280000 * 1389664739873948448591970304 := rfl
  have hBridge57 : ((q11EdgeS004G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P01AtanValue.lo)) = N3.frac (132835958274701122537398275937747) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((152096403661 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-122781503283 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.hi) - (1 : Rat)) = N3.frac (-122781503283) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55586589594957937943678812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (293261317107914113847 : Int) * (-122781503283 : Int) * (55586589594957937943678812160000 : Int) = (-36007065369262260834587466259701 : Int) * 202222834904961702500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.hi) - (1 : Rat))) = N3.frac (-36007065369262260834587466259701) (55586589594957937943678812160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (347416184968487112147992576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (135536119409 : Int) * (347416184968487112147992576 : Int) = (328822250968624767781328125 : Int) * 80889133961984681 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P01AtanValue.hi) = N3.frac (328822250968624767781328125) (347416184968487112147992576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55586589594957937943678812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (347416184968487112147992576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55586589594957937943678812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-36007065369262260834587466259701 : Int) * 347416184968487112147992576 + (328822250968624767781328125 : Int) * 55586589594957937943678812160000) * (55586589594957937943678812160000 : Int) = (16604494785717702010425033740299 : Int) * 55586589594957937943678812160000 * 347416184968487112147992576 := rfl
  have hBridge77 : ((q11EdgeS004G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P01AtanValue.hi)) = N3.frac (16604494785717702010425033740299) (55586589594957937943678812160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (444692716759663503549430497280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (328439561084 : Int) * 444692716759663503549430497280000 ≤ (132835958274701122537398275937747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6035979680589187521160960540672 rfl
  have hInt80 : (132835958274701122537398275937747 : Int) * 1099511627776 < ((328439561084 : Int)+1) * 444692716759663503549430497280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438656737079074316028269536739327 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P01AtanValue.lo))) = N3.frac (328439561084) 1099511627776 := root129_rdn_cert (328439561084 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55586589594957937943678812160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((328439561112 : Int)-1) * 55586589594957937943678812160000 < (16604494785717702010425033740299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17310457173093666835665229185023 rfl
  have hInt84 : (16604494785717702010425033740299 : Int) * 1099511627776 ≤ (328439561112 : Int) * 55586589594957937943678812160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38276132421864271108013582974976 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P01AtanValue.hi))) = N3.frac (328439561112) 1099511627776 := root129_rup_cert (328439561112 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P01.g.lo = N3.frac (82109890271) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (328439561084 : Int) * 274877906944 = (82109890271 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P01AtanValue.lo))) = q11EdgeS004G032082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P01.g.hi = N3.frac (41054945139) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (328439561112 : Int) * 137438953472 = (41054945139 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P01AtanValue.hi))) = q11EdgeS004G032082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P01.l.lo = N3.frac (1216771229253) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1216771229253 : Int) * 2199023255552 = (1216771229253 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.lo) = q11EdgeS004G032082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P01.l.hi = N3.frac (152096403661) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (152096403661 : Int) * 274877906944 = (152096403661 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P01LogValue.hi) = q11EdgeS004G032082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P01.a.lo = N3.frac (542144477635) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (542144477635 : Int) * 549755813888 = (542144477635 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G032082P01AtanValue.lo = q11EdgeS004G032082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P01.a.hi = N3.frac (135536119409) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (135536119409 : Int) * 137438953472 = (135536119409 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G032082P01AtanValue.hi = q11EdgeS004G032082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P01_exact : edge (q11EdgeS004G032082X - pinnedEdge 1) q11EdgeS004G032082Y = q11EdgeS004G032082P01 := by
  rw [q11EdgeS004G032082P01U_exact]
  exact q11EdgeS004G032082P01AtU_exact

end Li2Lean.P0.Q11Data
end
