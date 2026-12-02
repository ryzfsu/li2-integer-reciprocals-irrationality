/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G021.Coordinates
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
def q11EdgeS003G021082P07U : Rat := ((785140660629744580787 : Rat) / 637338722843675830625)
def q11EdgeS003G021082P07LogArgument : Rat := ((656886792264437016590486798370594369539369 : Rat) / 406200647636007836057440829680783687890625)
def q11EdgeS003G021082P07AtanArgument : Rat := ((785140660629744580787 : Rat) / 201099316981250000000)
theorem q11EdgeS003G021082P07U_exact : q11EdgeS003G021082X - pinnedEdge 7 = q11EdgeS003G021082P07U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637338722843675830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (36 : Int) * 5098709782749406645000) * (637338722843675830625 : Int) = (785140660629744580787 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 7) = N3.frac (785140660629744580787) (637338722843675830625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P07U = N3.frac (785140660629744580787) (637338722843675830625) := rfl
  have hInt9 : (637338722843675830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (637338722843675830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (785140660629744580787 : Int) * 637338722843675830625 = (785140660629744580787 : Int) * 637338722843675830625 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 7) = q11EdgeS003G021082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P07LogArgument_exact : q11EdgeS003G021082P07U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P07LogArgument := by
  have hBridge1 : q11EdgeS003G021082P07U = N3.frac (785140660629744580787) (637338722843675830625) := rfl
  have hInt2 : (637338722843675830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (637338722843675830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (785140660629744580787 : Int) * (785140660629744580787 : Int) * (406200647636007836057440829680783687890625 : Int) = (616445856974111751977635235870594369539369 : Int) * 637338722843675830625 * 637338722843675830625 := rfl
  have hBridge6 : (q11EdgeS003G021082P07U * q11EdgeS003G021082P07U) = N3.frac (616445856974111751977635235870594369539369) (406200647636007836057440829680783687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07U ^ 2) = (q11EdgeS003G021082P07U * q11EdgeS003G021082P07U) := pow_two q11EdgeS003G021082P07U
  have hBridge8 : (q11EdgeS003G021082P07U ^ 2) = N3.frac (616445856974111751977635235870594369539369) (406200647636007836057440829680783687890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321758907170000000 : Int) * (321758907170000000 : Int) * (1039873657948180060307048523982806241 : Int) = (103528794343232677408900000000000000 : Int) * 1019741956549881329 * 1019741956549881329 := rfl
  have hBridge14 : (q11EdgeS003G021082Y * q11EdgeS003G021082Y) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G021082Y ^ 2) = (q11EdgeS003G021082Y * q11EdgeS003G021082Y) := pow_two q11EdgeS003G021082Y
  have hBridge16 : (q11EdgeS003G021082Y ^ 2) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := hBridge15.trans hBridge14
  have hInt17 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((616445856974111751977635235870594369539369 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 406200647636007836057440829680783687890625) * (406200647636007836057440829680783687890625 : Int) = (656886792264437016590486798370594369539369 : Int) * 406200647636007836057440829680783687890625 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P07U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (656886792264437016590486798370594369539369) (406200647636007836057440829680783687890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P07LogArgument = N3.frac (656886792264437016590486798370594369539369) (406200647636007836057440829680783687890625) := rfl
  have hInt23 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (656886792264437016590486798370594369539369 : Int) * 406200647636007836057440829680783687890625 = (656886792264437016590486798370594369539369 : Int) * 406200647636007836057440829680783687890625 := rfl
  have hBridge26 : ((q11EdgeS003G021082P07U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P07AtanArgument_exact : q11EdgeS003G021082P07U / q11EdgeS003G021082Y = q11EdgeS003G021082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P07U = N3.frac (785140660629744580787) (637338722843675830625) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (637338722843675830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (201099316981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (785140660629744580787 : Int) * 1019741956549881329 * (201099316981250000000 : Int) = (785140660629744580787 : Int) * 637338722843675830625 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P07U / q11EdgeS003G021082Y) = N3.frac (785140660629744580787) (201099316981250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P07AtanArgument = N3.frac (785140660629744580787) (201099316981250000000) := rfl
  have hInt10 : (201099316981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (201099316981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785140660629744580787 : Int) * 201099316981250000000 = (785140660629744580787 : Int) * 201099316981250000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P07U / q11EdgeS003G021082Y) = q11EdgeS003G021082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P07LogK : Int := 1
def q11EdgeS003G021082P07LogDown : Rat := ((889036822603 : Rat) / 1099511627776)
def q11EdgeS003G021082P07LogUp : Rat := ((222259205651 : Rat) / 274877906944)
def q11EdgeS003G021082P07LogY : Rat := ((-210474805173 : Rat) / 1988548450379)
theorem q11EdgeS003G021082P07LogK_exact : logRed q11EdgeS003G021082P07LogArgument = q11EdgeS003G021082P07LogK := by
  have hBridge1 : q11EdgeS003G021082P07LogArgument = N3.frac (656886792264437016590486798370594369539369) (406200647636007836057440829680783687890625) := rfl
  have hInt2 : (406200647636007836057440829680783687890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-128738037703306562143246328642254260080521 : Int) * 656886792264437016590486798370594369539369 + (208188532247546272677564382136638501589106 : Int) * 406200647636007836057440829680783687890625 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P07LogArgument.num = (656886792264437016590486798370594369539369 : Int) ∧ q11EdgeS003G021082P07LogArgument.den = (406200647636007836057440829680783687890625 : Nat) := N3.canonical hInt2 (-128738037703306562143246328642254260080521) (208188532247546272677564382136638501589106) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 656886792264437016590486798370594369539369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (656886792264437016590486798370594369539369 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 656886792264437016590486798370594369539369 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 406200647636007836057440829680783687890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (406200647636007836057440829680783687890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 406200647636007836057440829680783687890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (656886792264437016590486798370594369539369 : Int) * 1 * (406200647636007836057440829680783687890625 : Int) = (656886792264437016590486798370594369539369 : Int) * 406200647636007836057440829680783687890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P07LogArgument / pow2z (0 : Int)) = N3.frac (656886792264437016590486798370594369539369) (406200647636007836057440829680783687890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (406200647636007836057440829680783687890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406200647636007836057440829680783687890624 rfl
  have hInt41 : (4 : Int) * 406200647636007836057440829680783687890625 < (656886792264437016590486798370594369539369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345857786249279705541697076388648357055606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G021082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 656886792264437016590486798370594369539369 : Int) - (Nat.log2 406200647636007836057440829680783687890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G021082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G021082P07LogDown_exact : rdn (q11EdgeS003G021082P07LogArgument / pow2z q11EdgeS003G021082P07LogK) = q11EdgeS003G021082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogArgument = N3.frac (656886792264437016590486798370594369539369) (406200647636007836057440829680783687890625) := rfl
  have hInt10 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812401295272015672114881659361567375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (656886792264437016590486798370594369539369 : Int) * 1 * (812401295272015672114881659361567375781250 : Int) = (656886792264437016590486798370594369539369 : Int) * 406200647636007836057440829680783687890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P07LogArgument / pow2z q11EdgeS003G021082P07LogK) = N3.frac (656886792264437016590486798370594369539369) (812401295272015672114881659361567375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812401295272015672114881659361567375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (889036822603 : Int) * 812401295272015672114881659361567375781250 ≤ (656886792264437016590486798370594369539369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31889427401397642522870446384685722319594 rfl
  have hInt18 : (656886792264437016590486798370594369539369 : Int) * 1099511627776 < ((889036822603 : Int)+1) * 812401295272015672114881659361567375781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780511867870618029592011212976881653461655 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P07LogArgument / pow2z q11EdgeS003G021082P07LogK)) = N3.frac (889036822603) 1099511627776 := root129_rdn_cert (889036822603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P07LogDown = N3.frac (889036822603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (889036822603 : Int) * 1099511627776 = (889036822603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P07LogArgument / pow2z q11EdgeS003G021082P07LogK)) = q11EdgeS003G021082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P07LogUp_exact : rup (q11EdgeS003G021082P07LogArgument / pow2z q11EdgeS003G021082P07LogK) = q11EdgeS003G021082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogArgument = N3.frac (656886792264437016590486798370594369539369) (406200647636007836057440829680783687890625) := rfl
  have hInt10 : (406200647636007836057440829680783687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812401295272015672114881659361567375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (656886792264437016590486798370594369539369 : Int) * 1 * (812401295272015672114881659361567375781250 : Int) = (656886792264437016590486798370594369539369 : Int) * 406200647636007836057440829680783687890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P07LogArgument / pow2z q11EdgeS003G021082P07LogK) = N3.frac (656886792264437016590486798370594369539369) (812401295272015672114881659361567375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812401295272015672114881659361567375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((889036822604 : Int)-1) * 812401295272015672114881659361567375781250 < (656886792264437016590486798370594369539369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31889427401397642522870446384685722319593 rfl
  have hInt18 : (656886792264437016590486798370594369539369 : Int) * 1099511627776 ≤ (889036822604 : Int) * 812401295272015672114881659361567375781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 780511867870618029592011212976881653461656 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P07LogArgument / pow2z q11EdgeS003G021082P07LogK)) = N3.frac (889036822604) 1099511627776 := root129_rup_cert (889036822604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P07LogUp = N3.frac (222259205651) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (889036822604 : Int) * 274877906944 = (222259205651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P07LogArgument / pow2z q11EdgeS003G021082P07LogK)) = q11EdgeS003G021082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P07LogY_exact : logCoordinate q11EdgeS003G021082P07LogDown = q11EdgeS003G021082P07LogY := by
  have hBridge1 : q11EdgeS003G021082P07LogDown = N3.frac (889036822603) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((889036822603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-210474805173 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P07LogDown - (1 : Rat)) = N3.frac (-210474805173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((889036822603 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1988548450379 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P07LogDown + (1 : Rat)) = N3.frac (1988548450379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-210474805173 : Int) * 1099511627776 * (1988548450379 : Int) = (-210474805173 : Int) * 1099511627776 * (1988548450379 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P07LogDown - (1 : Rat)) / (q11EdgeS003G021082P07LogDown + (1 : Rat))) = N3.frac (-210474805173) (1988548450379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P07LogDown = ((q11EdgeS003G021082P07LogDown - (1 : Rat)) / (q11EdgeS003G021082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P07LogDown = N3.frac (-210474805173) (1988548450379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt23 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-210474805173 : Int) * 1988548450379 = (-210474805173 : Int) * 1988548450379 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P07LogDown = q11EdgeS003G021082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P07LogH0 : Rat := ((373639001057256543661127365265055871272934615202413102282006355631506750110618419676374775434672378718624426564562362658471212 : Rat) / 372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385)
def q11EdgeS003G021082P07LogH1 : Rat := ((94772640677220359847104593864656079279697220932724286946653107908155881439827582584013651880523148289 : Rat) / 282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955)
def q11EdgeS003G021082P07LogH2 : Rat := ((4799538783431104291709032237972455951332064087032728341431539975969355645792 : Rat) / 23805526491755121606462083187635188455453605405495865379542775663498585132585)
def q11EdgeS003G021082P07LogH3 : Rat := ((173516001239963856258104844138313574266874071471495 : Rat) / 1204024800993554931649085091847713182383239442139837)
def q11EdgeS003G021082P07LogH4 : Rat := ((43896271127065455245719412 : Rat) / 391478169010967500299120459)
def q11EdgeS003G021082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P07LogP1 : Rat := ((44299643612612307559929 : Rat) / 3954324939504722225243641)
def q11EdgeS003G021082P07LogP2 : Rat := ((1962458424204462419915950984595042205926485041 : Rat) / 15636685727189025086351754439580690680301810936881)
def q11EdgeS003G021082P07LogP3 : Rat := ((86936208796826427951510464388952786385284556949450823690210429522089 : Rat) / 61832536342221095081719696591260229754424949105184065920890326398697623721)
def q11EdgeS003G021082P07LogP4 : Rat := ((3851243066731061772752771644537156281142380922683148547734212794764318117250685341196771681 : Rat) / 244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161)
def q11EdgeS003G021082P07LogP5 : Rat := ((170608695321730115628188291390760788649593037809094034642078555202299967946393981170778901496505315860645237570649 : Rat) / 966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201)
def q11EdgeS003G021082P07LogP6 : Rat := ((7557904399965400795511411574552881768433470700132271019219014982847558059748934908749315256429210555901755297220232479560586604938923921 : Rat) / 3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841)
theorem q11EdgeS003G021082P07LogH6_exact : hsum (q11EdgeS003G021082P07LogY ^ 2) 6 0 = q11EdgeS003G021082P07LogH6 := by
  have hBridge1 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt2 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge6 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge8 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P07LogH5_exact : hsum (q11EdgeS003G021082P07LogY ^ 2) 5 1 = q11EdgeS003G021082P07LogH5 := by
  have hBridge1 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt2 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge6 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge8 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44299643612612307559929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3954324939504722225243641 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH6)) = q11EdgeS003G021082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 5 0 q11EdgeS003G021082P07LogH6 q11EdgeS003G021082P07LogH5 q11EdgeS003G021082P07LogH6_exact hBridge32
theorem q11EdgeS003G021082P07LogH4_exact : hsum (q11EdgeS003G021082P07LogY ^ 2) 4 2 = q11EdgeS003G021082P07LogH4 := by
  have hBridge1 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt2 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge6 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge8 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogH4 = N3.frac (43896271127065455245719412) (391478169010967500299120459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43497574334551944477680051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44299643612612307559929 : Int) * (1 : Int) * (43497574334551944477680051 : Int) = (44299643612612307559929 : Int) * 3954324939504722225243641 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH5) = N3.frac (44299643612612307559929) (43497574334551944477680051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43497574334551944477680051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (391478169010967500299120459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43497574334551944477680051 + (44299643612612307559929 : Int) * 9) * (391478169010967500299120459 : Int) = (43896271127065455245719412 : Int) * 9 * 43497574334551944477680051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH5)) = N3.frac (43896271127065455245719412) (391478169010967500299120459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (391478169010967500299120459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (391478169010967500299120459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43896271127065455245719412 : Int) * 391478169010967500299120459 = (43896271127065455245719412 : Int) * 391478169010967500299120459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH5)) = q11EdgeS003G021082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 4 1 q11EdgeS003G021082P07LogH5 q11EdgeS003G021082P07LogH4 q11EdgeS003G021082P07LogH5_exact hBridge32
theorem q11EdgeS003G021082P07LogH3_exact : hsum (q11EdgeS003G021082P07LogY ^ 2) 3 3 = q11EdgeS003G021082P07LogH3 := by
  have hBridge1 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt2 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge6 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge8 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogH3 = N3.frac (173516001239963856258104844138313574266874071471495) (1204024800993554931649085091847713182383239442139837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P07LogH4 = N3.frac (43896271127065455245719412) (391478169010967500299120459) := rfl
  have hInt19 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391478169010967500299120459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172003542999079275949869298835387597483319920305691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44299643612612307559929 : Int) * (43896271127065455245719412 : Int) * (172003542999079275949869298835387597483319920305691 : Int) = (216065462983511472605077900417996683364878737972 : Int) * 3954324939504722225243641 * 391478169010967500299120459 := rfl
  have hBridge23 : ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH4) = N3.frac (216065462983511472605077900417996683364878737972) (172003542999079275949869298835387597483319920305691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172003542999079275949869298835387597483319920305691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1204024800993554931649085091847713182383239442139837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172003542999079275949869298835387597483319920305691 + (216065462983511472605077900417996683364878737972 : Int) * 7) * (1204024800993554931649085091847713182383239442139837 : Int) = (173516001239963856258104844138313574266874071471495 : Int) * 7 * 172003542999079275949869298835387597483319920305691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH4)) = N3.frac (173516001239963856258104844138313574266874071471495) (1204024800993554931649085091847713182383239442139837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1204024800993554931649085091847713182383239442139837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1204024800993554931649085091847713182383239442139837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173516001239963856258104844138313574266874071471495 : Int) * 1204024800993554931649085091847713182383239442139837 = (173516001239963856258104844138313574266874071471495 : Int) * 1204024800993554931649085091847713182383239442139837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH4)) = q11EdgeS003G021082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 3 2 q11EdgeS003G021082P07LogH4 q11EdgeS003G021082P07LogH3 q11EdgeS003G021082P07LogH4_exact hBridge32
theorem q11EdgeS003G021082P07LogH2_exact : hsum (q11EdgeS003G021082P07LogY ^ 2) 2 4 = q11EdgeS003G021082P07LogH2 := by
  have hBridge1 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt2 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge6 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge8 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogH2 = N3.frac (4799538783431104291709032237972455951332064087032728341431539975969355645792) (23805526491755121606462083187635188455453605405495865379542775663498585132585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P07LogH3 = N3.frac (173516001239963856258104844138313574266874071471495) (1204024800993554931649085091847713182383239442139837) := rfl
  have hInt19 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1204024800993554931649085091847713182383239442139837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4761105298351024321292416637527037691090721081099173075908555132699717026517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44299643612612307559929 : Int) * (173516001239963856258104844138313574266874071471495 : Int) * (4761105298351024321292416637527037691090721081099173075908555132699717026517 : Int) = (7686697016015994083323120089083652048268601186711053104596968653927723855 : Int) * 3954324939504722225243641 * 1204024800993554931649085091847713182383239442139837 := rfl
  have hBridge23 : ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH3) = N3.frac (7686697016015994083323120089083652048268601186711053104596968653927723855) (4761105298351024321292416637527037691090721081099173075908555132699717026517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4761105298351024321292416637527037691090721081099173075908555132699717026517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23805526491755121606462083187635188455453605405495865379542775663498585132585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4761105298351024321292416637527037691090721081099173075908555132699717026517 + (7686697016015994083323120089083652048268601186711053104596968653927723855 : Int) * 5) * (23805526491755121606462083187635188455453605405495865379542775663498585132585 : Int) = (4799538783431104291709032237972455951332064087032728341431539975969355645792 : Int) * 5 * 4761105298351024321292416637527037691090721081099173075908555132699717026517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH3)) = N3.frac (4799538783431104291709032237972455951332064087032728341431539975969355645792) (23805526491755121606462083187635188455453605405495865379542775663498585132585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23805526491755121606462083187635188455453605405495865379542775663498585132585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23805526491755121606462083187635188455453605405495865379542775663498585132585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4799538783431104291709032237972455951332064087032728341431539975969355645792 : Int) * 23805526491755121606462083187635188455453605405495865379542775663498585132585 = (4799538783431104291709032237972455951332064087032728341431539975969355645792 : Int) * 23805526491755121606462083187635188455453605405495865379542775663498585132585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH3)) = q11EdgeS003G021082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 2 3 q11EdgeS003G021082P07LogH3 q11EdgeS003G021082P07LogH2 q11EdgeS003G021082P07LogH3_exact hBridge32
theorem q11EdgeS003G021082P07LogH1_exact : hsum (q11EdgeS003G021082P07LogY ^ 2) 1 5 = q11EdgeS003G021082P07LogH1 := by
  have hBridge1 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt2 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge6 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge8 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogH1 = N3.frac (94772640677220359847104593864656079279697220932724286946653107908155881439827582584013651880523148289) (282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P07LogH2 = N3.frac (4799538783431104291709032237972455951332064087032728341431539975969355645792) (23805526491755121606462083187635188455453605405495865379542775663498585132585) := rfl
  have hInt19 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23805526491755121606462083187635188455453605405495865379542775663498585132585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94134787104387633553425850519095268731283435627866990186721770500718444533489525615215679981913141985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44299643612612307559929 : Int) * (4799538783431104291709032237972455951332064087032728341431539975969355645792 : Int) * (94134787104387633553425850519095268731283435627866990186721770500718444533489525615215679981913141985 : Int) = (212617857610908764559581115186936849471261768285765586643779135812478968779352322932657299536668768 : Int) * 3954324939504722225243641 * 23805526491755121606462083187635188455453605405495865379542775663498585132585 := rfl
  have hBridge23 : ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH2) = N3.frac (212617857610908764559581115186936849471261768285765586643779135812478968779352322932657299536668768) (94134787104387633553425850519095268731283435627866990186721770500718444533489525615215679981913141985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94134787104387633553425850519095268731283435627866990186721770500718444533489525615215679981913141985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94134787104387633553425850519095268731283435627866990186721770500718444533489525615215679981913141985 + (212617857610908764559581115186936849471261768285765586643779135812478968779352322932657299536668768 : Int) * 3) * (282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955 : Int) = (94772640677220359847104593864656079279697220932724286946653107908155881439827582584013651880523148289 : Int) * 3 * 94134787104387633553425850519095268731283435627866990186721770500718444533489525615215679981913141985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH2)) = N3.frac (94772640677220359847104593864656079279697220932724286946653107908155881439827582584013651880523148289) (282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94772640677220359847104593864656079279697220932724286946653107908155881439827582584013651880523148289 : Int) * 282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955 = (94772640677220359847104593864656079279697220932724286946653107908155881439827582584013651880523148289 : Int) * 282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH2)) = q11EdgeS003G021082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 1 4 q11EdgeS003G021082P07LogH2 q11EdgeS003G021082P07LogH1 q11EdgeS003G021082P07LogH2_exact hBridge32
theorem q11EdgeS003G021082P07LogH0_exact : hsum (q11EdgeS003G021082P07LogY ^ 2) 0 6 = q11EdgeS003G021082P07LogH0 := by
  have hBridge1 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt2 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge6 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge8 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P07LogH0 = N3.frac (373639001057256543661127365265055871272934615202413102282006355631506750110618419676374775434672378718624426564562362658471212) (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P07LogH1 = N3.frac (94772640677220359847104593864656079279697220932724286946653107908155881439827582584013651880523148289) (282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955) := rfl
  have hInt19 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44299643612612307559929 : Int) * (94772640677220359847104593864656079279697220932724286946653107908155881439827582584013651880523148289 : Int) * (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 : Int) = (1399464735409008757459408335641495338808239554188346507084265055376768655407511530800631291060099069715038383678946207103827 : Int) * 3954324939504722225243641 * 282404361313162900660277551557285806193850306883600970560165311502155333600468576845647039945739425955 := rfl
  have hBridge23 : ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH1) = N3.frac (1399464735409008757459408335641495338808239554188346507084265055376768655407511530800631291060099069715038383678946207103827) (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 + (1399464735409008757459408335641495338808239554188346507084265055376768655407511530800631291060099069715038383678946207103827 : Int) * 1) * (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 : Int) = (373639001057256543661127365265055871272934615202413102282006355631506750110618419676374775434672378718624426564562362658471212 : Int) * 1 * 372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH1)) = N3.frac (373639001057256543661127365265055871272934615202413102282006355631506750110618419676374775434672378718624426564562362658471212) (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (373639001057256543661127365265055871272934615202413102282006355631506750110618419676374775434672378718624426564562362658471212 : Int) * 372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 = (373639001057256543661127365265055871272934615202413102282006355631506750110618419676374775434672378718624426564562362658471212 : Int) * 372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P07LogY ^ 2) * q11EdgeS003G021082P07LogH1)) = q11EdgeS003G021082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 0 5 q11EdgeS003G021082P07LogH1 q11EdgeS003G021082P07LogH0 q11EdgeS003G021082P07LogH1_exact hBridge32
theorem q11EdgeS003G021082P07LogP0_exact : (q11EdgeS003G021082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P07LogP0 := by
  have hBridge1 : q11EdgeS003G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P07LogP1_exact : (q11EdgeS003G021082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P07LogP1 := by
  have hBridge1 : q11EdgeS003G021082P07LogP1 = N3.frac (44299643612612307559929) (3954324939504722225243641) := rfl
  have hBridge2 : q11EdgeS003G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt4 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge8 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge10 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (44299643612612307559929 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1 * 3954324939504722225243641 := rfl
  have hBridge15 : (q11EdgeS003G021082P07LogP0 * (q11EdgeS003G021082P07LogY ^ 2)) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44299643612612307559929 : Int) * 3954324939504722225243641 = (44299643612612307559929 : Int) * 3954324939504722225243641 := rfl
  have hBridge19 : (q11EdgeS003G021082P07LogP0 * (q11EdgeS003G021082P07LogY ^ 2)) = q11EdgeS003G021082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 0 q11EdgeS003G021082P07LogP0 q11EdgeS003G021082P07LogP1 q11EdgeS003G021082P07LogP0_exact hBridge19
theorem q11EdgeS003G021082P07LogP2_exact : (q11EdgeS003G021082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P07LogP2 := by
  have hBridge1 : q11EdgeS003G021082P07LogP2 = N3.frac (1962458424204462419915950984595042205926485041) (15636685727189025086351754439580690680301810936881) := rfl
  have hBridge2 : q11EdgeS003G021082P07LogP1 = N3.frac (44299643612612307559929) (3954324939504722225243641) := rfl
  have hBridge3 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt4 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge8 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge10 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge9.trans hBridge8
  have hInt11 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15636685727189025086351754439580690680301810936881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44299643612612307559929 : Int) * (44299643612612307559929 : Int) * (15636685727189025086351754439580690680301810936881 : Int) = (1962458424204462419915950984595042205926485041 : Int) * 3954324939504722225243641 * 3954324939504722225243641 := rfl
  have hBridge15 : (q11EdgeS003G021082P07LogP1 * (q11EdgeS003G021082P07LogY ^ 2)) = N3.frac (1962458424204462419915950984595042205926485041) (15636685727189025086351754439580690680301810936881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15636685727189025086351754439580690680301810936881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15636685727189025086351754439580690680301810936881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1962458424204462419915950984595042205926485041 : Int) * 15636685727189025086351754439580690680301810936881 = (1962458424204462419915950984595042205926485041 : Int) * 15636685727189025086351754439580690680301810936881 := rfl
  have hBridge19 : (q11EdgeS003G021082P07LogP1 * (q11EdgeS003G021082P07LogY ^ 2)) = q11EdgeS003G021082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 1 q11EdgeS003G021082P07LogP1 q11EdgeS003G021082P07LogP2 q11EdgeS003G021082P07LogP1_exact hBridge19
theorem q11EdgeS003G021082P07LogP3_exact : (q11EdgeS003G021082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P07LogP3 := by
  have hBridge1 : q11EdgeS003G021082P07LogP3 = N3.frac (86936208796826427951510464388952786385284556949450823690210429522089) (61832536342221095081719696591260229754424949105184065920890326398697623721) := rfl
  have hBridge2 : q11EdgeS003G021082P07LogP2 = N3.frac (1962458424204462419915950984595042205926485041) (15636685727189025086351754439580690680301810936881) := rfl
  have hBridge3 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt4 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge8 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge10 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge9.trans hBridge8
  have hInt11 : (15636685727189025086351754439580690680301810936881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61832536342221095081719696591260229754424949105184065920890326398697623721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1962458424204462419915950984595042205926485041 : Int) * (44299643612612307559929 : Int) * (61832536342221095081719696591260229754424949105184065920890326398697623721 : Int) = (86936208796826427951510464388952786385284556949450823690210429522089 : Int) * 15636685727189025086351754439580690680301810936881 * 3954324939504722225243641 := rfl
  have hBridge15 : (q11EdgeS003G021082P07LogP2 * (q11EdgeS003G021082P07LogY ^ 2)) = N3.frac (86936208796826427951510464388952786385284556949450823690210429522089) (61832536342221095081719696591260229754424949105184065920890326398697623721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61832536342221095081719696591260229754424949105184065920890326398697623721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61832536342221095081719696591260229754424949105184065920890326398697623721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86936208796826427951510464388952786385284556949450823690210429522089 : Int) * 61832536342221095081719696591260229754424949105184065920890326398697623721 = (86936208796826427951510464388952786385284556949450823690210429522089 : Int) * 61832536342221095081719696591260229754424949105184065920890326398697623721 := rfl
  have hBridge19 : (q11EdgeS003G021082P07LogP2 * (q11EdgeS003G021082P07LogY ^ 2)) = q11EdgeS003G021082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 2 q11EdgeS003G021082P07LogP2 q11EdgeS003G021082P07LogP3 q11EdgeS003G021082P07LogP2_exact hBridge19
theorem q11EdgeS003G021082P07LogP4_exact : (q11EdgeS003G021082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P07LogP4 := by
  have hBridge1 : q11EdgeS003G021082P07LogP4 = N3.frac (3851243066731061772752771644537156281142380922683148547734212794764318117250685341196771681) (244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161) := rfl
  have hBridge2 : q11EdgeS003G021082P07LogP3 = N3.frac (86936208796826427951510464388952786385284556949450823690210429522089) (61832536342221095081719696591260229754424949105184065920890326398697623721) := rfl
  have hBridge3 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt4 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge8 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge10 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge9.trans hBridge8
  have hInt11 : (61832536342221095081719696591260229754424949105184065920890326398697623721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86936208796826427951510464388952786385284556949450823690210429522089 : Int) * (44299643612612307559929 : Int) * (244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161 : Int) = (3851243066731061772752771644537156281142380922683148547734212794764318117250685341196771681 : Int) * 61832536342221095081719696591260229754424949105184065920890326398697623721 * 3954324939504722225243641 := rfl
  have hBridge15 : (q11EdgeS003G021082P07LogP3 * (q11EdgeS003G021082P07LogY ^ 2)) = N3.frac (3851243066731061772752771644537156281142380922683148547734212794764318117250685341196771681) (244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3851243066731061772752771644537156281142380922683148547734212794764318117250685341196771681 : Int) * 244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161 = (3851243066731061772752771644537156281142380922683148547734212794764318117250685341196771681 : Int) * 244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161 := rfl
  have hBridge19 : (q11EdgeS003G021082P07LogP3 * (q11EdgeS003G021082P07LogY ^ 2)) = q11EdgeS003G021082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 3 q11EdgeS003G021082P07LogP3 q11EdgeS003G021082P07LogP4 q11EdgeS003G021082P07LogP3_exact hBridge19
theorem q11EdgeS003G021082P07LogP5_exact : (q11EdgeS003G021082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P07LogP5 := by
  have hBridge1 : q11EdgeS003G021082P07LogP5 = N3.frac (170608695321730115628188291390760788649593037809094034642078555202299967946393981170778901496505315860645237570649) (966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201) := rfl
  have hBridge2 : q11EdgeS003G021082P07LogP4 = N3.frac (3851243066731061772752771644537156281142380922683148547734212794764318117250685341196771681) (244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161) := rfl
  have hBridge3 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt4 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge8 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge10 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge9.trans hBridge8
  have hInt11 : (244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3851243066731061772752771644537156281142380922683148547734212794764318117250685341196771681 : Int) * (44299643612612307559929 : Int) * (966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201 : Int) = (170608695321730115628188291390760788649593037809094034642078555202299967946393981170778901496505315860645237570649 : Int) * 244505940530876970268638572776870827873463469163290883601874728573294661125946819779780986966008161 * 3954324939504722225243641 := rfl
  have hBridge15 : (q11EdgeS003G021082P07LogP4 * (q11EdgeS003G021082P07LogY ^ 2)) = N3.frac (170608695321730115628188291390760788649593037809094034642078555202299967946393981170778901496505315860645237570649) (966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170608695321730115628188291390760788649593037809094034642078555202299967946393981170778901496505315860645237570649 : Int) * 966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201 = (170608695321730115628188291390760788649593037809094034642078555202299967946393981170778901496505315860645237570649 : Int) * 966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201 := rfl
  have hBridge19 : (q11EdgeS003G021082P07LogP4 * (q11EdgeS003G021082P07LogY ^ 2)) = q11EdgeS003G021082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 4 q11EdgeS003G021082P07LogP4 q11EdgeS003G021082P07LogP5 q11EdgeS003G021082P07LogP4_exact hBridge19
theorem q11EdgeS003G021082P07LogP6_exact : (q11EdgeS003G021082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P07LogP6 := by
  have hBridge1 : q11EdgeS003G021082P07LogP6 = N3.frac (7557904399965400795511411574552881768433470700132271019219014982847558059748934908749315256429210555901755297220232479560586604938923921) (3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841) := rfl
  have hBridge2 : q11EdgeS003G021082P07LogP5 = N3.frac (170608695321730115628188291390760788649593037809094034642078555202299967946393981170778901496505315860645237570649) (966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201) := rfl
  have hBridge3 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hInt4 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge8 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge10 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge9.trans hBridge8
  have hInt11 : (966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170608695321730115628188291390760788649593037809094034642078555202299967946393981170778901496505315860645237570649 : Int) * (44299643612612307559929 : Int) * (3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841 : Int) = (7557904399965400795511411574552881768433470700132271019219014982847558059748934908749315256429210555901755297220232479560586604938923921 : Int) * 966855938498305285464072615401076301127600975709674690324472962535402549234314047131361413360031895191972436833463419354201 * 3954324939504722225243641 := rfl
  have hBridge15 : (q11EdgeS003G021082P07LogP5 * (q11EdgeS003G021082P07LogY ^ 2)) = N3.frac (7557904399965400795511411574552881768433470700132271019219014982847558059748934908749315256429210555901755297220232479560586604938923921) (3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7557904399965400795511411574552881768433470700132271019219014982847558059748934908749315256429210555901755297220232479560586604938923921 : Int) * 3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841 = (7557904399965400795511411574552881768433470700132271019219014982847558059748934908749315256429210555901755297220232479560586604938923921 : Int) * 3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841 := rfl
  have hBridge19 : (q11EdgeS003G021082P07LogP5 * (q11EdgeS003G021082P07LogY ^ 2)) = q11EdgeS003G021082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07LogY ^ 2) 5 q11EdgeS003G021082P07LogP5 q11EdgeS003G021082P07LogP6 q11EdgeS003G021082P07LogP5_exact hBridge19
def q11EdgeS003G021082P07LogPositive : QI := ⟨((264248075925 : Rat) / 549755813888), ((528496151853 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082P07LogPositive_exact : logPos q11EdgeS003G021082P07LogArgument q11EdgeS003G021082P07LogK = q11EdgeS003G021082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P07LogArgument q11EdgeS003G021082P07LogK q11EdgeS003G021082P07LogDown q11EdgeS003G021082P07LogUp q11EdgeS003G021082P07LogY q11EdgeS003G021082P07LogH0 q11EdgeS003G021082P07LogP6 q11EdgeS003G021082P07LogPositive
    q11EdgeS003G021082P07LogDown_exact q11EdgeS003G021082P07LogUp_exact q11EdgeS003G021082P07LogY_exact q11EdgeS003G021082P07LogH0_exact q11EdgeS003G021082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P07LogDown = N3.frac (889036822603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P07LogUp = N3.frac (222259205651) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G021082P07LogY = N3.frac (-210474805173) (1988548450379) := rfl
  have hBridge7 : q11EdgeS003G021082P07LogH0 = N3.frac (373639001057256543661127365265055871272934615202413102282006355631506750110618419676374775434672378718624426564562362658471212) (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385) := rfl
  have hBridge8 : q11EdgeS003G021082P07LogP6 = N3.frac (7557904399965400795511411574552881768433470700132271019219014982847558059748934908749315256429210555901755297220232479560586604938923921) (3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (889036822603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 889036822602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1988548450379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1988548450378 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-210474805173 : Int) * 1 < (0 : Int) * 1988548450379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210474805172 rfl
  have hBridge16 : q11EdgeS003G021082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082P07LogY) = N3.frac (210474805173) (1988548450379) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-210474805173) (1988548450379))
  have hInt18 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-210474805173 : Int) * (373639001057256543661127365265055871272934615202413102282006355631506750110618419676374775434672378718624426564562362658471212 : Int) * (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 : Int) = (-78641595952560412044955150337701442011130680642695621662267809405089134609966808079930130570544295299886947567735108986550298683729179676 : Int) * 1988548450379 * 372239536321847534903667956929414375934126375648224755774922090576129981455210908145574144143612279648909388180883416451367385 := rfl
  have hBridge22 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0) = N3.frac (-78641595952560412044955150337701442011130680642695621662267809405089134609966808079930130570544295299886947567735108986550298683729179676) (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78641595952560412044955150337701442011130680642695621662267809405089134609966808079930130570544295299886947567735108986550298683729179676 : Int) * (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 : Int) = (-157283191905120824089910300675402884022261361285391243324535618810178269219933616159860261141088590599773895135470217973100597367458359352 : Int) * 1 * 740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) = N3.frac (-157283191905120824089910300675402884022261361285391243324535618810178269219933616159860261141088590599773895135470217973100597367458359352) (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7602742820212884714631112088784768449311101674103826785952495105236003403143274037479137962072145832271612989199002047645032533735186679025407243131824111183739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210474805173 : Int) * (7557904399965400795511411574552881768433470700132271019219014982847558059748934908749315256429210555901755297220232479560586604938923921 : Int) * (7602742820212884714631112088784768449311101674103826785952495105236003403143274037479137962072145832271612989199002047645032533735186679025407243131824111183739 : Int) = (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333 : Int) * 1988548450379 * 3823262550512092480314990081707783991053298973678326255982553230834589787669978324114866890586755017580402849895877250330257256673841252772101885841 := rfl
  have hBridge32 : ((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) = N3.frac (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333) (7602742820212884714631112088784768449311101674103826785952495105236003403143274037479137962072145832271612989199002047645032533735186679025407243131824111183739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1988548450379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-210474805173 : Int) * (-210474805173 : Int) * (3954324939504722225243641 : Int) = (44299643612612307559929 : Int) * 1988548450379 * 1988548450379 := rfl
  have hBridge37 : (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) = N3.frac (44299643612612307559929) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082P07LogY ^ 2) = (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogY) := pow_two q11EdgeS003G021082P07LogY
  have hBridge39 : (q11EdgeS003G021082P07LogY ^ 2) = N3.frac (44299643612612307559929) (3954324939504722225243641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3954324939504722225243641 - (44299643612612307559929 : Int) * 1) * (3954324939504722225243641 : Int) = (3910025295892109917683712 : Int) * 1 * 3954324939504722225243641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2)) = N3.frac (3910025295892109917683712) (3954324939504722225243641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7602742820212884714631112088784768449311101674103826785952495105236003403143274037479137962072145832271612989199002047645032533735186679025407243131824111183739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3954324939504722225243641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7517570558811432529512634944103130737975553486687306905082110955373590266804902248692744254998156398064057999716591444850575164812294579046991117593028170088448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3910025295892109917683712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333 : Int) * 3954324939504722225243641 * (7517570558811432529512634944103130737975553486687306905082110955373590266804902248692744254998156398064057999716591444850575164812294579046991117593028170088448 : Int) = (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333 : Int) * 7602742820212884714631112088784768449311101674103826785952495105236003403143274037479137962072145832271612989199002047645032533735186679025407243131824111183739 * (3910025295892109917683712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))) = N3.frac (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333) (7517570558811432529512634944103130737975553486687306905082110955373590266804902248692744254998156398064057999716591444850575164812294579046991117593028170088448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7517570558811432529512634944103130737975553486687306905082110955373590266804902248692744254998156398064057999716591444850575164812294579046991117593028170088448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333 : Int) * (3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224 : Int) = (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333 : Int) * 1 * 7517570558811432529512634944103130737975553486687306905082110955373590266804902248692744254998156398064057999716591444850575164812294579046991117593028170088448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2)))) = N3.frac (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333) (3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G021082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G021082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((222259205651 : Int) * 1099511627776 - (889036822603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G021082P07LogUp - q11EdgeS003G021082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (889036822603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889036822603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (889036822603 : Int) = (1 : Int) * 1099511627776 * (889036822603 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082P07LogUp - q11EdgeS003G021082P07LogDown) / q11EdgeS003G021082P07LogDown) = N3.frac (1) (889036822603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157283191905120824089910300675402884022261361285391243324535618810178269219933616159860261141088590599773895135470217973100597367458359352 : Int) * 3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224 - (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333 : Int) * 740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915) * (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) = (-307490629484450216958749790661912961870226474472124114891943638763623824594824260433371829537634110180292425419193170663137099713344518623813813674641438320320517 : Int) * 740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 * 3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) = N3.frac (-307490629484450216958749790661912961870226474472124114891943638763623824594824260433371829537634110180292425419193170663137099713344518623813813674641438320320517) (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-307490629484450216958749790661912961870226474472124114891943638763623824594824260433371829537634110180292425419193170663137099713344518623813813674641438320320517 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240) * (138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 : Int) = (66336161302033872806227348488971566613250073092981932237907196210321394735574344240048935079108811818369999919555139202990493698220605658786116258294297472976923561675220873483 : Int) * 1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) + ((q11EdgeS003G021082P07LogK : Rat) * L2.lo)) = N3.frac (66336161302033872806227348488971566613250073092981932237907196210321394735574344240048935079108811818369999919555139202990493698220605658786116258294297472976923561675220873483) (138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157283191905120824089910300675402884022261361285391243324535618810178269219933616159860261141088590599773895135470217973100597367458359352 : Int) * 3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224 + (1590748456098877200376123564052234954796738447022543648100156317131807719384462968213270661694094627419616971511149139609281170324113531836744243333 : Int) * 740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915) * (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) = (-307490629483225340647553655217623346725906253556930626287736280154586704230632768489445793052109891770787972556080065595073514875845372122664246255127145252954107 : Int) * 740216353122607400934990030795143872347772354878428979718527054524618353949641658787498772884029376727234362044480695535625928657371488915 * 3758785279405716264756317472051565368987776743343653452541055477686795133402451124346372127499078199032028999858295722425287582406147289523495558796514085044224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) = N3.frac (-307490629483225340647553655217623346725906253556930626287736280154586704230632768489445793052109891770787972556080065595073514875845372122664246255127145252954107) (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (889036822603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-307490629483225340647553655217623346725906253556930626287736280154586704230632768489445793052109891770787972556080065595073514875845372122664246255127145252954107 : Int) * 889036822603 + (1 : Int) * 1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240) * (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) = (-307490629481597587672897150249808515619678451543568204014376531790426847086581852825013120614139204670281329215921737225149179114115402680630049911210216472748027 : Int) * 1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 * 889036822603 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) + ((q11EdgeS003G021082P07LogUp - q11EdgeS003G021082P07LogDown) / q11EdgeS003G021082P07LogDown)) = N3.frac (-307490629481597587672897150249808515619678451543568204014376531790426847086581852825013120614139204670281329215921737225149179114115402680630049911210216472748027) (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-307490629481597587672897150249808515619678451543568204014376531790426847086581852825013120614139204670281329215921737225149179114115402680630049911210216472748027 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240) * (138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 : Int) = (66336161302305920734779954379691518911650876196933936054953113818523783888813662512379040388581358318851076109774882792831883522532296923541126813815078852108148746128866381557 : Int) * 1447132332571200761931182226739852667060294046187306579228306358909416126359943682873353269087145106627331164945443853133735719226366706466545790136657922742026240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) + ((q11EdgeS003G021082P07LogUp - q11EdgeS003G021082P07LogDown) / q11EdgeS003G021082P07LogDown)) + ((q11EdgeS003G021082P07LogK : Rat) * L2.hi)) = N3.frac (66336161302305920734779954379691518911650876196933936054953113818523783888813662512379040388581358318851076109774882792831883522532296923541126813815078852108148746128866381557) (138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (528496151850 : Int) * 138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 ≤ (66336161302033872806227348488971566613250073092981932237907196210321394735574344240048935079108811818369999919555139202990493698220605658786116258294297472976923561675220873483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22876643034015095283790430338439573057423024153134861742590694076438150699777916377858667903302280177895206453181915517966952302966128206459637070404623382249632047625884663808 rfl
  have hInt115 : (66336161302033872806227348488971566613250073092981932237907196210321394735574344240048935079108811818369999919555139202990493698220605658786116258294297472976923561675220873483 : Int) * 1099511627776 < ((528496151850 : Int)+1) * 138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115132650767407096520254505530763295123833655971844784866554123171850588157485999911790653565732401774326775067036347453313691086389217182577093708924478441750367952374115336191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) + ((q11EdgeS003G021082P07LogK : Rat) * L2.lo))) = N3.frac (528496151850) 1099511627776 := root129_rdn_cert (528496151850 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((528496151853 : Int)-1) * 138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 < (66336161302305920734779954379691518911650876196933936054953113818523783888813662512379040388581358318851076109774882792831883522532296923541126813815078852108148746128866381557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45977916187135362227801682775773339186850719360297733654490566710229809879464233026219859693033365266238129012593612962515986822597271181102533075750019002083253847340175327231 rfl
  have hInt119 : (66336161302305920734779954379691518911650876196933936054953113818523783888813662512379040388581358318851076109774882792831883522532296923541126813815078852108148746128866381557 : Int) * 1099511627776 ≤ (528496151853 : Int) * 138009293801422191804044935869202868181256680124979646609144817248288738857263916289649321469034681952221981520218262971280643389355345389036730779329101824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92031377614286829576243253093429528994405960764681912954654250538058928977799683263429461776001316685983852507624650008764656566758074207934197703579082821916746152659824672768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) + ((q11EdgeS003G021082P07LogUp - q11EdgeS003G021082P07LogDown) / q11EdgeS003G021082P07LogDown)) + ((q11EdgeS003G021082P07LogK : Rat) * L2.hi))) = N3.frac (528496151853) 1099511627776 := root129_rup_cert (528496151853 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082P07LogPositive.lo = N3.frac (264248075925) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G021082P07LogPositive.hi = N3.frac (528496151853) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (528496151850 : Int) * 549755813888 = (264248075925 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) + ((q11EdgeS003G021082P07LogK : Rat) * L2.lo))) = q11EdgeS003G021082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (528496151853 : Int) * 1099511627776 = (528496151853 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082P07LogY * q11EdgeS003G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P07LogY) * q11EdgeS003G021082P07LogP6) / ((1 : Rat) - (q11EdgeS003G021082P07LogY ^ 2))))) + ((q11EdgeS003G021082P07LogUp - q11EdgeS003G021082P07LogDown) / q11EdgeS003G021082P07LogDown)) + ((q11EdgeS003G021082P07LogK : Rat) * L2.hi))) = q11EdgeS003G021082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082P07LogValue : QI := ⟨((264248075925 : Rat) / 549755813888), ((528496151853 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082P07LogValue_exact : logI q11EdgeS003G021082P07LogArgument = q11EdgeS003G021082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P07LogArgument q11EdgeS003G021082P07LogK q11EdgeS003G021082P07LogPositive q11EdgeS003G021082P07LogValue q11EdgeS003G021082P07LogK_exact q11EdgeS003G021082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P07LogArgument = N3.frac (656886792264437016590486798370594369539369) (406200647636007836057440829680783687890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (406200647636007836057440829680783687890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406200647636007836057440829680783687890624 rfl
  have hInt7 : (0 : Int) * 406200647636007836057440829680783687890625 < (656886792264437016590486798370594369539369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656886792264437016590486798370594369539368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P07LogPositive.lo = N3.frac (264248075925) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G021082P07LogPositive.hi = N3.frac (528496151853) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G021082P07LogValue.lo = N3.frac (264248075925) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G021082P07LogValue.hi = N3.frac (528496151853) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (264248075925 : Int) * 549755813888 = (264248075925 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G021082P07LogPositive.lo = q11EdgeS003G021082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (528496151853 : Int) * 1099511627776 = (528496151853 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G021082P07LogPositive.hi = q11EdgeS003G021082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P07AtanMagnitude : Rat := ((785140660629744580787 : Rat) / 201099316981250000000)
def q11EdgeS003G021082P07AtanReduced : Rat := ((201099316981250000000 : Rat) / 785140660629744580787)
def q11EdgeS003G021082P07AtanRatio : Rat := ((19256607295255419213 : Rat) / 3341661959500228323148)
def q11EdgeS003G021082P07AtanDown : Rat := ((6336027967 : Rat) / 1099511627776)
def q11EdgeS003G021082P07AtanUp : Rat := ((99000437 : Rat) / 17179869184)
def q11EdgeS003G021082P07AtanIndex : Nat := 1
theorem q11EdgeS003G021082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P07AtanArgument = q11EdgeS003G021082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P07AtanArgument = N3.frac (785140660629744580787) (201099316981250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (201099316981250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201099316981249999999 rfl
  have hInt5 : (0 : Int) * 201099316981250000000 ≤ (785140660629744580787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 785140660629744580787 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P07AtanMagnitude = N3.frac (785140660629744580787) (201099316981250000000) := rfl
  have hInt8 : (201099316981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (201099316981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (785140660629744580787 : Int) * 201099316981250000000 = (785140660629744580787 : Int) * 201099316981250000000 := rfl
  have hBridge11 : q11EdgeS003G021082P07AtanArgument = q11EdgeS003G021082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P07AtanMagnitude = q11EdgeS003G021082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P07AtanMagnitude = N3.frac (785140660629744580787) (201099316981250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (201099316981250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201099316981249999999 rfl
  have hInt5 : (1 : Int) * 201099316981250000000 < (785140660629744580787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584041343648494580786 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (201099316981250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 201099316981250000000 * (785140660629744580787 : Int) = (201099316981250000000 : Int) * 1 * (785140660629744580787 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P07AtanMagnitude) = N3.frac (201099316981250000000) (785140660629744580787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P07AtanReduced = N3.frac (201099316981250000000) (785140660629744580787) := rfl
  have hInt14 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (201099316981250000000 : Int) * 785140660629744580787 = (201099316981250000000 : Int) * 785140660629744580787 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P07AtanMagnitude) = q11EdgeS003G021082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P07AtanIndex_exact : atIdx q11EdgeS003G021082P07AtanReduced = q11EdgeS003G021082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P07AtanReduced = N3.frac (201099316981250000000) (785140660629744580787) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (785140660629744580787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785140660629744580786 rfl
  have hInt12 : (1 : Int) * 785140660629744580787 ≤ (201099316981250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 823653875220255419213 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (785140660629744580787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785140660629744580786 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (201099316981250000000 : Int) * 8 < (3 : Int) * 785140660629744580787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746627446039233742360 rfl
  have hBridge25 : q11EdgeS003G021082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P07AtanIndex]
theorem q11EdgeS003G021082P07AtanRatio_exact : (q11EdgeS003G021082P07AtanReduced - (q11EdgeS003G021082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P07AtanReduced * ((q11EdgeS003G021082P07AtanIndex : Rat) / 4)) = q11EdgeS003G021082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P07AtanReduced = N3.frac (201099316981250000000) (785140660629744580787) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3140562642518978323148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((201099316981250000000 : Int) * 4 - (1 : Int) * 785140660629744580787) * (3140562642518978323148 : Int) = (19256607295255419213 : Int) * 785140660629744580787 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P07AtanReduced - ((q11EdgeS003G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (19256607295255419213) (3140562642518978323148) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201099316981250000000 : Int) * (1 : Int) * (785140660629744580787 : Int) = (50274829245312500000 : Int) * 785140660629744580787 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P07AtanReduced * ((q11EdgeS003G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (50274829245312500000) (785140660629744580787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 785140660629744580787 + (50274829245312500000 : Int) * 1) * (785140660629744580787 : Int) = (835415489875057080787 : Int) * 1 * 785140660629744580787 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P07AtanReduced * ((q11EdgeS003G021082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (835415489875057080787) (785140660629744580787) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3140562642518978323148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (785140660629744580787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3341661959500228323148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (835415489875057080787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (19256607295255419213 : Int) * 785140660629744580787 * (3341661959500228323148 : Int) = (19256607295255419213 : Int) * 3140562642518978323148 * (835415489875057080787 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P07AtanReduced - ((q11EdgeS003G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P07AtanReduced * ((q11EdgeS003G021082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19256607295255419213) (3341661959500228323148) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P07AtanRatio = N3.frac (19256607295255419213) (3341661959500228323148) := rfl
  have hInt35 : (3341661959500228323148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3341661959500228323148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (19256607295255419213 : Int) * 3341661959500228323148 = (19256607295255419213 : Int) * 3341661959500228323148 := rfl
  have hBridge38 : ((q11EdgeS003G021082P07AtanReduced - ((q11EdgeS003G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P07AtanReduced * ((q11EdgeS003G021082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P07AtanDown_exact : rdn q11EdgeS003G021082P07AtanRatio = q11EdgeS003G021082P07AtanDown := by
  have hBridge1 : q11EdgeS003G021082P07AtanRatio = N3.frac (19256607295255419213) (3341661959500228323148) := rfl
  have hInt2 : 0 < (3341661959500228323148 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6336027967 : Int) * 3341661959500228323148 ≤ (19256607295255419213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 996014622219653380172 rfl
  have hInt4 : (19256607295255419213 : Int) * 1099511627776 < ((6336027967 : Int)+1) * 3341661959500228323148 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2345647337280574942975 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P07AtanRatio) = N3.frac (6336027967) 1099511627776 := root129_rdn_cert (6336027967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6336027967 : Int) * 1099511627776 = (6336027967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P07AtanRatio) = q11EdgeS003G021082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P07AtanUp_exact : rup q11EdgeS003G021082P07AtanRatio = q11EdgeS003G021082P07AtanUp := by
  have hBridge1 : q11EdgeS003G021082P07AtanRatio = N3.frac (19256607295255419213) (3341661959500228323148) := rfl
  have hInt2 : 0 < (3341661959500228323148 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6336027968 : Int)-1) * 3341661959500228323148 < (19256607295255419213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996014622219653380171 rfl
  have hInt4 : (19256607295255419213 : Int) * 1099511627776 ≤ (6336027968 : Int) * 3341661959500228323148 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2345647337280574942976 rfl
  have hBridge5 : (rup q11EdgeS003G021082P07AtanRatio) = N3.frac (6336027968) 1099511627776 := root129_rup_cert (6336027968 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P07AtanUp = N3.frac (99000437) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6336027968 : Int) * 17179869184 = (99000437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P07AtanRatio) = q11EdgeS003G021082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P07AtanH0 : Rat := ((8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G021082P07AtanH1 : Rat := ((2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G021082P07AtanH2 : Rat := ((1224395973828668102898337895063561715768273810418175179400800152275872063813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G021082P07AtanH3 : Rat := ((144684925184802663816282823665437576141621256115519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G021082P07AtanH4 : Rat := ((13297822708507333466390135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G021082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P07AtanP1 : Rat := ((40145250398606153089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G021082P07AtanP2 : Rat := ((1611641129566787493479219780411304241921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G021082P07AtanP3 : Rat := ((64699736699151146439224427765265380648884327291317217443969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G021082P07AtanP4 : Rat := ((2597387130511310713109107872646869510724418015832796844928067974182208493770241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G021082P07AtanP5 : Rat := ((104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G021082P07AtanP6 : Rat := ((4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G021082P07AtanH6_exact : hsum (-q11EdgeS003G021082P07AtanDown ^ 2) 6 0 = q11EdgeS003G021082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge8 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (-40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P07AtanH5_exact : hsum (-q11EdgeS003G021082P07AtanDown ^ 2) 5 1 = q11EdgeS003G021082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge8 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (-40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-40145250398606153089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH6)) = q11EdgeS003G021082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P07AtanDown ^ 2) 5 0 q11EdgeS003G021082P07AtanH6 q11EdgeS003G021082P07AtanH5 q11EdgeS003G021082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cef0413d22e40cd4 : q11EdgeS003G021082P07AtanH4 = N3.frac (13297822708507333466390135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanH4_exact : hsum (-q11EdgeS003G021082P07AtanDown ^ 2) 4 2 = q11EdgeS003G021082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge8 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (-40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P07AtanH4 = N3.frac (13297822708507333466390135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cef0413d22e40cd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-40145250398606153089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-40145250398606153089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH5) = N3.frac (-40145250398606153089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-40145250398606153089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297822708507333466390135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH5)) = N3.frac (13297822708507333466390135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297822708507333466390135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297822708507333466390135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH5)) = q11EdgeS003G021082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P07AtanDown ^ 2) 4 1 q11EdgeS003G021082P07AtanH5 q11EdgeS003G021082P07AtanH4 q11EdgeS003G021082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_47355d357e2868ed : q11EdgeS003G021082P07AtanH3 = N3.frac (144684925184802663816282823665437576141621256115519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanH3_exact : hsum (-q11EdgeS003G021082P07AtanDown ^ 2) 3 3 = q11EdgeS003G021082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge8 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (-40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P07AtanH3 = N3.frac (144684925184802663816282823665437576141621256115519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47355d357e2868ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P07AtanH4 = N3.frac (13297822708507333466390135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cef0413d22e40cd4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-40145250398606153089 : Int) * (13297822708507333466390135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-533844422389297983139253353491829188009377015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH4) = N3.frac (-533844422389297983139253353491829188009377015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-533844422389297983139253353491829188009377015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684925184802663816282823665437576141621256115519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH4)) = N3.frac (144684925184802663816282823665437576141621256115519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684925184802663816282823665437576141621256115519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684925184802663816282823665437576141621256115519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH4)) = q11EdgeS003G021082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P07AtanDown ^ 2) 3 2 q11EdgeS003G021082P07AtanH4 q11EdgeS003G021082P07AtanH3 q11EdgeS003G021082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_882c84eab8136e92 : q11EdgeS003G021082P07AtanH2 = N3.frac (1224395973828668102898337895063561715768273810418175179400800152275872063813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanH2_exact : hsum (-q11EdgeS003G021082P07AtanDown ^ 2) 2 4 = q11EdgeS003G021082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge8 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (-40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P07AtanH2 = N3.frac (1224395973828668102898337895063561715768273810418175179400800152275872063813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_882c84eab8136e92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P07AtanH3 = N3.frac (144684925184802663816282823665437576141621256115519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47355d357e2868ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-40145250398606153089 : Int) * (144684925184802663816282823665437576141621256115519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-5808412550447500577454590256163140034506023325751715494589043982688191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH3) = N3.frac (-5808412550447500577454590256163140034506023325751715494589043982688191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-5808412550447500577454590256163140034506023325751715494589043982688191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224395973828668102898337895063561715768273810418175179400800152275872063813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH3)) = N3.frac (1224395973828668102898337895063561715768273810418175179400800152275872063813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224395973828668102898337895063561715768273810418175179400800152275872063813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224395973828668102898337895063561715768273810418175179400800152275872063813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH3)) = q11EdgeS003G021082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P07AtanDown ^ 2) 2 3 q11EdgeS003G021082P07AtanH3 q11EdgeS003G021082P07AtanH2 q11EdgeS003G021082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3485ebc8c2ede633 : q11EdgeS003G021082P07AtanH1 = N3.frac (2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanH1_exact : hsum (-q11EdgeS003G021082P07AtanDown ^ 2) 1 5 = q11EdgeS003G021082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge8 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (-40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P07AtanH1 = N3.frac (2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3485ebc8c2ede633
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P07AtanH2 = N3.frac (1224395973828668102898337895063561715768273810418175179400800152275872063813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_882c84eab8136e92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-40145250398606153089 : Int) * (1224395973828668102898337895063561715768273810418175179400800152275872063813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-49153682956397107143384814662666530573302392848818302845656470981408337756959609879223055068357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH2) = N3.frac (-49153682956397107143384814662666530573302392848818302845656470981408337756959609879223055068357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-49153682956397107143384814662666530573302392848818302845656470981408337756959609879223055068357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH2)) = N3.frac (2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH2)) = q11EdgeS003G021082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P07AtanDown ^ 2) 1 4 q11EdgeS003G021082P07AtanH2 q11EdgeS003G021082P07AtanH1 q11EdgeS003G021082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44d88a46a290c4b6 : q11EdgeS003G021082P07AtanH0 = N3.frac (8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanH0_exact : hsum (-q11EdgeS003G021082P07AtanDown ^ 2) 0 6 = q11EdgeS003G021082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge8 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (-40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P07AtanH0 = N3.frac (8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44d88a46a290c4b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P07AtanH1 = N3.frac (2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3485ebc8c2ede633
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-40145250398606153089 : Int) * (2467015872805694748059106685811170025835550420929085130985987400563682374938882875666641987356676923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-99038969951120523753099565374412438704705294000216851078152508026993281165427529402815703799548683185916514015651465147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH1) = N3.frac (-99038969951120523753099565374412438704705294000216851078152508026993281165427529402815703799548683185916514015651465147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-99038969951120523753099565374412438704705294000216851078152508026993281165427529402815703799548683185916514015651465147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH1)) = N3.frac (8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P07AtanDown ^ 2)) * q11EdgeS003G021082P07AtanH1)) = q11EdgeS003G021082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P07AtanDown ^ 2) 0 5 q11EdgeS003G021082P07AtanH1 q11EdgeS003G021082P07AtanH0 q11EdgeS003G021082P07AtanH1_exact hBridge33
theorem q11EdgeS003G021082P07AtanP0_exact : (q11EdgeS003G021082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4d8997d3814b473 : q11EdgeS003G021082P07AtanP1 = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanP1_exact : (q11EdgeS003G021082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P07AtanP1 = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4d8997d3814b473
  have hBridge2 : q11EdgeS003G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge10 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (40145250398606153089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P07AtanP0 * (q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40145250398606153089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (40145250398606153089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P07AtanP0 * (q11EdgeS003G021082P07AtanDown ^ 2)) = q11EdgeS003G021082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07AtanDown ^ 2) 0 q11EdgeS003G021082P07AtanP0 q11EdgeS003G021082P07AtanP1 q11EdgeS003G021082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed63377081e0a8b1 : q11EdgeS003G021082P07AtanP2 = N3.frac (1611641129566787493479219780411304241921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanP2_exact : (q11EdgeS003G021082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P07AtanP2 = N3.frac (1611641129566787493479219780411304241921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed63377081e0a8b1
  have hBridge2 : q11EdgeS003G021082P07AtanP1 = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4d8997d3814b473
  have hBridge3 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge10 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40145250398606153089 : Int) * (40145250398606153089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1611641129566787493479219780411304241921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P07AtanP1 * (q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (1611641129566787493479219780411304241921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1611641129566787493479219780411304241921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1611641129566787493479219780411304241921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P07AtanP1 * (q11EdgeS003G021082P07AtanDown ^ 2)) = q11EdgeS003G021082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07AtanDown ^ 2) 1 q11EdgeS003G021082P07AtanP1 q11EdgeS003G021082P07AtanP2 q11EdgeS003G021082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6eb7acaae9358033 : q11EdgeS003G021082P07AtanP3 = N3.frac (64699736699151146439224427765265380648884327291317217443969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanP3_exact : (q11EdgeS003G021082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P07AtanP3 = N3.frac (64699736699151146439224427765265380648884327291317217443969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6eb7acaae9358033
  have hBridge2 : q11EdgeS003G021082P07AtanP2 = N3.frac (1611641129566787493479219780411304241921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed63377081e0a8b1
  have hBridge3 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge10 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1611641129566787493479219780411304241921 : Int) * (40145250398606153089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (64699736699151146439224427765265380648884327291317217443969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P07AtanP2 * (q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (64699736699151146439224427765265380648884327291317217443969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64699736699151146439224427765265380648884327291317217443969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (64699736699151146439224427765265380648884327291317217443969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P07AtanP2 * (q11EdgeS003G021082P07AtanDown ^ 2)) = q11EdgeS003G021082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07AtanDown ^ 2) 2 q11EdgeS003G021082P07AtanP2 q11EdgeS003G021082P07AtanP3 q11EdgeS003G021082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8ef4cb9017325026 : q11EdgeS003G021082P07AtanP4 = N3.frac (2597387130511310713109107872646869510724418015832796844928067974182208493770241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanP4_exact : (q11EdgeS003G021082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P07AtanP4 = N3.frac (2597387130511310713109107872646869510724418015832796844928067974182208493770241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ef4cb9017325026
  have hBridge2 : q11EdgeS003G021082P07AtanP3 = N3.frac (64699736699151146439224427765265380648884327291317217443969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6eb7acaae9358033
  have hBridge3 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge10 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64699736699151146439224427765265380648884327291317217443969 : Int) * (40145250398606153089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2597387130511310713109107872646869510724418015832796844928067974182208493770241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P07AtanP3 * (q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (2597387130511310713109107872646869510724418015832796844928067974182208493770241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2597387130511310713109107872646869510724418015832796844928067974182208493770241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2597387130511310713109107872646869510724418015832796844928067974182208493770241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P07AtanP3 * (q11EdgeS003G021082P07AtanDown ^ 2)) = q11EdgeS003G021082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07AtanDown ^ 2) 3 q11EdgeS003G021082P07AtanP3 q11EdgeS003G021082P07AtanP4 q11EdgeS003G021082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa61e1bc86c6b464 : q11EdgeS003G021082P07AtanP5 = N3.frac (104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanP5_exact : (q11EdgeS003G021082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P07AtanP5 = N3.frac (104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa61e1bc86c6b464
  have hBridge2 : q11EdgeS003G021082P07AtanP4 = N3.frac (2597387130511310713109107872646869510724418015832796844928067974182208493770241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ef4cb9017325026
  have hBridge3 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge10 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2597387130511310713109107872646869510724418015832796844928067974182208493770241 : Int) * (40145250398606153089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P07AtanP4 * (q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P07AtanP4 * (q11EdgeS003G021082P07AtanDown ^ 2)) = q11EdgeS003G021082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07AtanDown ^ 2) 4 q11EdgeS003G021082P07AtanP4 q11EdgeS003G021082P07AtanP5 q11EdgeS003G021082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bd9e2d99cc7e868c : q11EdgeS003G021082P07AtanP6 = N3.frac (4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanP6_exact : (q11EdgeS003G021082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P07AtanP6 = N3.frac (4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bd9e2d99cc7e868c
  have hBridge2 : q11EdgeS003G021082P07AtanP5 = N3.frac (104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa61e1bc86c6b464
  have hBridge3 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6336027967 : Int) * (6336027967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40145250398606153089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P07AtanDown ^ 2) = (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanDown) := pow_two q11EdgeS003G021082P07AtanDown
  have hBridge10 : (q11EdgeS003G021082P07AtanDown ^ 2) = N3.frac (40145250398606153089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104272756736493688581433353779991550069902626178535482448325965836971961644401265953146786838424449 : Int) * (40145250398606153089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P07AtanP5 * (q11EdgeS003G021082P07AtanDown ^ 2)) = N3.frac (4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P07AtanP5 * (q11EdgeS003G021082P07AtanDown ^ 2)) = q11EdgeS003G021082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P07AtanDown ^ 2) 5 q11EdgeS003G021082P07AtanP5 q11EdgeS003G021082P07AtanP6 q11EdgeS003G021082P07AtanP5_exact hBridge19
def q11EdgeS003G021082P07AtanSeries : QI := ⟨((890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273 : Rat) / (45045 * 2 ^ 520)), ((890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G021082P07AtanShifted : QI := ⟨((3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G021082P07AtanPositive : QI := ⟨((19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G021082P07AtanValue : QI := ⟨((725707989839 : Rat) / 549755813888), ((45356749365 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_33eca202cf169262 : q11EdgeS003G021082P07AtanSeries.lo = N3.frac (890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49771f50ec0019c1 : q11EdgeS003G021082P07AtanSeries.hi = N3.frac (890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanSeries_exact : atser q11EdgeS003G021082P07AtanRatio = q11EdgeS003G021082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P07AtanRatio q11EdgeS003G021082P07AtanDown q11EdgeS003G021082P07AtanUp q11EdgeS003G021082P07AtanH0 q11EdgeS003G021082P07AtanP6 q11EdgeS003G021082P07AtanSeries
    q11EdgeS003G021082P07AtanDown_exact q11EdgeS003G021082P07AtanUp_exact q11EdgeS003G021082P07AtanH0_exact q11EdgeS003G021082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P07AtanDown = N3.frac (6336027967) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P07AtanUp = N3.frac (99000437) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G021082P07AtanH0 = N3.frac (8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44d88a46a290c4b6
  have hBridge7 : q11EdgeS003G021082P07AtanP6 = N3.frac (4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bd9e2d99cc7e868c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6336027967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6336027967 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G021082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6336027967 : Int) * (8947396788601187142634006831425061732113725866859259255107156517905317017007189311862318333411878037242218574371554413082693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (56690956284423108545129885329178245599374029116991585093262531279294424877758566120023133813954489773959764440345038210554213531675131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanH0) = N3.frac (56690956284423108545129885329178245599374029116991585093262531279294424877758566120023133813954489773959764440345038210554213531675131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6336027967 : Int) * (4186055928939485686242646609609320435321767035883866438603111542632591113390729681434413240590690727022716225654472961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26522967437186745958629596066582385222063330583218870319082003147340610100119331460105442968617716046263492650051423559541300287 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanP6) = N3.frac (26522967437186745958629596066582385222063330583218870319082003147340610100119331460105442968617716046263492650051423559541300287) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (26522967437186745958629596066582385222063330583218870319082003147340610100119331460105442968617716046263492650051423559541300287 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (26522967437186745958629596066582385222063330583218870319082003147340610100119331460105442968617716046263492650051423559541300287 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanP6) / (13 : Rat)) = N3.frac (26522967437186745958629596066582385222063330583218870319082003147340610100119331460105442968617716046263492650051423559541300287) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((56690956284423108545129885329178245599374029116991585093262531279294424877758566120023133813954489773959764440345038210554213531675131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (26522967437186745958629596066582385222063330583218870319082003147340610100119331460105442968617716046263492650051423559541300287 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanH0) - ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanP6) / (13 : Rat))) = N3.frac (890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((56690956284423108545129885329178245599374029116991585093262531279294424877758566120023133813954489773959764440345038210554213531675131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (26522967437186745958629596066582385222063330583218870319082003147340610100119331460105442968617716046263492650051423559541300287 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (890957090281483148492996987387575570379726603453799460664412267964356192940172168660923829617548119529527179275775997854562995999253261083225671305418752512183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanH0) + ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanP6) / (13 : Rat))) = N3.frac (890957090281483148492996987387575570379726603453799460664412267964356192940172168660923829617548119529527179275775997854562995999253261083225671305418752512183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((99000437 : Int) * 1099511627776 - (6336027967 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G021082P07AtanUp - q11EdgeS003G021082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((890957090281483148492996987387575570379726603453799460664412267964356192940172168660923829617548119529527179275775997854562995999253261083225671305418752512183 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanH0) + ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P07AtanUp - q11EdgeS003G021082P07AtanDown)) = N3.frac (890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G021082P07AtanSeries.lo = N3.frac (890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33eca202cf169262
  have hBridge52 : q11EdgeS003G021082P07AtanSeries.hi = N3.frac (890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49771f50ec0019c1
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanH0) - ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanP6) / (13 : Rat))) = q11EdgeS003G021082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanH0) + ((q11EdgeS003G021082P07AtanDown * q11EdgeS003G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P07AtanUp - q11EdgeS003G021082P07AtanDown)) = q11EdgeS003G021082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0039934abc8bf20b : q11EdgeS003G021082P07AtanShifted.lo = N3.frac (3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_773dccdcbf3dcce2 : q11EdgeS003G021082P07AtanShifted.hi = N3.frac (3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanShifted_exact : atanS q11EdgeS003G021082P07AtanReduced = q11EdgeS003G021082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P07AtanReduced q11EdgeS003G021082P07AtanRatio q11EdgeS003G021082P07AtanIndex q11EdgeS003G021082P07AtanSeries q11EdgeS003G021082P07AtanShifted
    q11EdgeS003G021082P07AtanIndex_exact q11EdgeS003G021082P07AtanRatio_exact q11EdgeS003G021082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P07AtanSeries.lo = N3.frac (890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33eca202cf169262
  have hBridge9 : q11EdgeS003G021082P07AtanSeries.hi = N3.frac (890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49771f50ec0019c1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (890957090281483148492996987203771406040022453960496359922996338375457311998465397349685547806477691535700212257245278082042223798647257018369306037797541523273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P07AtanSeries.lo) = N3.frac (3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (890957090422102311941980857450159617595759779696245064000755893454806918186497038636060171975867307942022175116670401966926757327578715147699212117040593490103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P07AtanSeries.hi) = N3.frac (3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P07AtanShifted.lo = N3.frac (3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0039934abc8bf20b
  have hBridge21 : q11EdgeS003G021082P07AtanShifted.hi = N3.frac (3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_773dccdcbf3dcce2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P07AtanSeries.lo) = q11EdgeS003G021082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P07AtanSeries.hi) = q11EdgeS003G021082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_31f7de7cc50a1d7b : q11EdgeS003G021082P07AtanPositive.lo = N3.frac (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fbbd53403d1cc59 : q11EdgeS003G021082P07AtanPositive.hi = N3.frac (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P07AtanPositive_exact : atanP q11EdgeS003G021082P07AtanMagnitude = q11EdgeS003G021082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P07AtanMagnitude q11EdgeS003G021082P07AtanReduced q11EdgeS003G021082P07AtanShifted q11EdgeS003G021082P07AtanPositive
    q11EdgeS003G021082P07AtanReduced_exact q11EdgeS003G021082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P07AtanMagnitude = N3.frac (785140660629744580787) (201099316981250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (201099316981250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201099316981249999999 rfl
  have hInt7 : (1 : Int) * 201099316981250000000 < (785140660629744580787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584041343648494580786 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P07AtanShifted.lo = N3.frac (3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0039934abc8bf20b
  have hBridge24 : q11EdgeS003G021082P07AtanShifted.hi = N3.frac (3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_773dccdcbf3dcce2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3697175735828059964367941954512238868683357568114886806146235749169192186167192645423251585383598253487359146413664287503732919650720779680072084919165212361366285210467691783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P07AtanShifted.hi) = N3.frac (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3697175735814649475880869135675361853935061112042044202314976854422954927413015051447670662602079600259154165384819421293383183830373879371500072396592667482657694025434534649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P07AtanShifted.lo) = N3.frac (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P07AtanPositive.lo = N3.frac (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f7de7cc50a1d7b
  have hBridge46 : q11EdgeS003G021082P07AtanPositive.hi = N3.frac (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fbbd53403d1cc59
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P07AtanShifted.hi) = q11EdgeS003G021082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P07AtanShifted.lo) = q11EdgeS003G021082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P07AtanValue_exact : atanI q11EdgeS003G021082P07AtanArgument = q11EdgeS003G021082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P07AtanArgument q11EdgeS003G021082P07AtanMagnitude q11EdgeS003G021082P07AtanPositive q11EdgeS003G021082P07AtanValue
    q11EdgeS003G021082P07AtanMagnitude_exact q11EdgeS003G021082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P07AtanArgument = N3.frac (785140660629744580787) (201099316981250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (201099316981250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201099316981249999999 rfl
  have hInt7 : (0 : Int) * 201099316981250000000 ≤ (785140660629744580787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 785140660629744580787 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P07AtanPositive.lo = N3.frac (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f7de7cc50a1d7b
  have hBridge10 : q11EdgeS003G021082P07AtanPositive.hi = N3.frac (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fbbd53403d1cc59
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1451415979678 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10251832756250547648633312815920788960498335198590200535275994467091706183674504943172227700153478428200584688582323237578057353868105416264987739098531036872957197164899991552 rfl
  have hInt13 : (19464197242632436965605026673353159588246075245817039751741546577503424968017509007185354362316289097999317679584188806906496295809011315727031687059449731782118634521678320377 : Int) * 1099511627776 < ((1451415979678 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4493155237017623404841100173439131420661528897810784808951491500497328502230351589299462430728556847685584380070271102282961778242835336743730613427813155127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P07AtanPositive.lo) = N3.frac (1451415979678) 1099511627776 := root129_rdn_cert (1451415979678 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1451415979680 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10251832869736547918017613754260146750487744001253179262326425218617997597367929541959142036930854120150739139979582315593012769361141375854160441004437850013317128443444330495 rfl
  have hInt17 : (19464197242645847454165824432156377458261743766836681957478604792731667153492824030998880458527332033889881111267443849496276876972621187734908795242576980425870817469343198471 : Int) * 1099511627776 ≤ (1451415979680 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4493155123531623135456799235099773630672120095147806081901060748971037088536926990512548093951181155735429928673012024268006362749799377154557911521906341986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G021082P07AtanPositive.hi) = N3.frac (1451415979680) 1099511627776 := root129_rup_cert (1451415979680 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P07AtanValue.lo = N3.frac (725707989839) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G021082P07AtanValue.hi = N3.frac (45356749365) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1451415979678 : Int) * 549755813888 = (725707989839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P07AtanPositive.lo) = q11EdgeS003G021082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1451415979680 : Int) * 34359738368 = (45356749365 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P07AtanPositive.hi) = q11EdgeS003G021082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P07 : EV := ⟨⟨((-285500160031 : Rat) / 549755813888), ((-571000320059 : Rat) / 1099511627776)⟩, ⟨((264248075925 : Rat) / 1099511627776), ((528496151853 : Rat) / 2199023255552)⟩, ⟨((725707989839 : Rat) / 549755813888), ((45356749365 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G021082P07AtU_exact : edge q11EdgeS003G021082P07U q11EdgeS003G021082Y = q11EdgeS003G021082P07 := by
  refine q11Edge082_exact q11EdgeS003G021082P07U q11EdgeS003G021082Y q11EdgeS003G021082P07LogArgument q11EdgeS003G021082P07AtanArgument q11EdgeS003G021082P07LogValue q11EdgeS003G021082P07AtanValue q11EdgeS003G021082P07
    q11EdgeS003G021082P07LogArgument_exact q11EdgeS003G021082P07AtanArgument_exact q11EdgeS003G021082P07LogValue_exact q11EdgeS003G021082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P07U = N3.frac (785140660629744580787) (637338722843675830625) := rfl
  have hBridge5 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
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
  have hInt17 : 0 < (637338722843675830625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637338722843675830624 rfl
  have hInt18 : (0 : Int) * 637338722843675830625 ≤ (785140660629744580787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 785140660629744580787 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P07LogValue.lo = N3.frac (264248075925) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G021082P07LogValue.hi = N3.frac (528496151853) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (264248075925 : Int) * (1099511627776 : Int) = (264248075925 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.lo) = N3.frac (264248075925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (528496151853 : Int) * (2199023255552 : Int) = (528496151853 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.hi) = N3.frac (528496151853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P07AtanValue.lo = N3.frac (725707989839) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G021082P07AtanValue.hi = N3.frac (45356749365) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((264248075925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-835263551851 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.lo) - (1 : Rat)) = N3.frac (-835263551851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (637338722843675830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (700761336598526928117762621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (785140660629744580787 : Int) * (-835263551851 : Int) * (700761336598526928117762621440000 : Int) = (-655799376900241056967068632886737 : Int) * 637338722843675830625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.lo) - (1 : Rat))) = N3.frac (-655799376900241056967068632886737) (700761336598526928117762621440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (725707989839 : Int) * (4379758353740793300736016384 : Int) = (1824242263555735189418984375 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P07AtanValue.lo) = N3.frac (1824242263555735189418984375) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (700761336598526928117762621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (700761336598526928117762621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-655799376900241056967068632886737 : Int) * 4379758353740793300736016384 + (1824242263555735189418984375 : Int) * 700761336598526928117762621440000) * (700761336598526928117762621440000 : Int) = (-363920614731323426660031132886737 : Int) * 700761336598526928117762621440000 * 4379758353740793300736016384 := rfl
  have hBridge57 : ((q11EdgeS003G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P07AtanValue.lo)) = N3.frac (-363920614731323426660031132886737) (700761336598526928117762621440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((528496151853 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1670527103699 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1670527103699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (637338722843675830625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (785140660629744580787 : Int) * (-1670527103699 : Int) * (1401522673197053856235525242880000 : Int) = (-1311598753798126691952248032031113 : Int) * 637338722843675830625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1311598753798126691952248032031113) (1401522673197053856235525242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (273734897108799581296001024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (45356749365 : Int) * (273734897108799581296001024 : Int) = (114015141472390558180078125 : Int) * 1019741956549881329 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P07AtanValue.hi) = N3.frac (114015141472390558180078125) (273734897108799581296001024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (273734897108799581296001024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1311598753798126691952248032031113 : Int) * 273734897108799581296001024 + (114015141472390558180078125 : Int) * 1401522673197053856235525242880000) * (1401522673197053856235525242880000 : Int) = (-727841229459487034070248032031113 : Int) * 1401522673197053856235525242880000 * 273734897108799581296001024 := rfl
  have hBridge77 : ((q11EdgeS003G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P07AtanValue.hi)) = N3.frac (-727841229459487034070248032031113) (1401522673197053856235525242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (700761336598526928117762621440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-571000320062 : Int) * 700761336598526928117762621440000 ≤ (-363920614731323426660031132886737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353804611275138190446578618073088 rfl
  have hInt80 : (-363920614731323426660031132886737 : Int) * 1099511627776 < ((-571000320062 : Int)+1) * 700761336598526928117762621440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346956725323388737671184003366911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P07AtanValue.lo))) = N3.frac (-571000320062) 1099511627776 := root129_rdn_cert (-571000320062 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1401522673197053856235525242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-571000320059 : Int)-1) * 1401522673197053856235525242880000 < (-727841229459487034070248032031113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378821882997355996099594065805311 rfl
  have hInt84 : (-727841229459487034070248032031113 : Int) * 1099511627776 ≤ (-571000320059 : Int) * 1401522673197053856235525242880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22700790199697860135931177074688 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P07AtanValue.hi))) = N3.frac (-571000320059) 1099511627776 := root129_rup_cert (-571000320059 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P07.g.lo = N3.frac (-285500160031) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-571000320062 : Int) * 549755813888 = (-285500160031 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P07AtanValue.lo))) = q11EdgeS003G021082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P07.g.hi = N3.frac (-571000320059) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-571000320059 : Int) * 1099511627776 = (-571000320059 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P07AtanValue.hi))) = q11EdgeS003G021082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P07.l.lo = N3.frac (264248075925) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (264248075925 : Int) * 1099511627776 = (264248075925 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.lo) = q11EdgeS003G021082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P07.l.hi = N3.frac (528496151853) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (528496151853 : Int) * 2199023255552 = (528496151853 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P07LogValue.hi) = q11EdgeS003G021082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P07.a.lo = N3.frac (725707989839) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (725707989839 : Int) * 549755813888 = (725707989839 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G021082P07AtanValue.lo = q11EdgeS003G021082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P07.a.hi = N3.frac (45356749365) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (45356749365 : Int) * 34359738368 = (45356749365 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G021082P07AtanValue.hi = q11EdgeS003G021082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P07_exact : edge (q11EdgeS003G021082X - pinnedEdge 7) q11EdgeS003G021082Y = q11EdgeS003G021082P07 := by
  rw [q11EdgeS003G021082P07U_exact]
  exact q11EdgeS003G021082P07AtU_exact

end Li2Lean.P0.Q11Data
end
