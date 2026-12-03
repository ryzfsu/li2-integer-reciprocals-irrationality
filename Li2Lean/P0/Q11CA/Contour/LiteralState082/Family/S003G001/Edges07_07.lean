/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082P07U : Rat := ((793913382118616212067 : Rat) / 630459236105225680625)
def q11EdgeS003G001082P07LogArgument : Rat := ((648191445844153665031828729453123516412489 : Rat) / 397478848390384700439907448862994500390625)
def q11EdgeS003G001082P07AtanArgument : Rat := ((793913382118616212067 : Rat) / 133764672231250000000)
theorem q11EdgeS003G001082P07U_exact : q11EdgeS003G001082X - pinnedEdge 7 = q11EdgeS003G001082P07U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630459236105225680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (36 : Int) * 5043673888841805445000) * (630459236105225680625 : Int) = (793913382118616212067 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 7) = N3.frac (793913382118616212067) (630459236105225680625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P07U = N3.frac (793913382118616212067) (630459236105225680625) := rfl
  have hInt9 : (630459236105225680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630459236105225680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (793913382118616212067 : Int) * 630459236105225680625 = (793913382118616212067 : Int) * 630459236105225680625 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 7) = q11EdgeS003G001082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P07LogArgument_exact : q11EdgeS003G001082P07U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P07LogArgument := by
  have hBridge1 : q11EdgeS003G001082P07U = N3.frac (793913382118616212067) (630459236105225680625) := rfl
  have hInt2 : (630459236105225680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630459236105225680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (793913382118616212067 : Int) * (793913382118616212067 : Int) * (397478848390384700439907448862994500390625 : Int) = (630298458307019920178352166953123516412489 : Int) * 630459236105225680625 * 630459236105225680625 := rfl
  have hBridge6 : (q11EdgeS003G001082P07U * q11EdgeS003G001082P07U) = N3.frac (630298458307019920178352166953123516412489) (397478848390384700439907448862994500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07U ^ 2) = (q11EdgeS003G001082P07U * q11EdgeS003G001082P07U) := pow_two q11EdgeS003G001082P07U
  have hBridge8 : (q11EdgeS003G001082P07U ^ 2) = N3.frac (630298458307019920178352166953123516412489) (397478848390384700439907448862994500390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((630298458307019920178352166953123516412489 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 397478848390384700439907448862994500390625) * (397478848390384700439907448862994500390625 : Int) = (648191445844153665031828729453123516412489 : Int) * 397478848390384700439907448862994500390625 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P07U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (648191445844153665031828729453123516412489) (397478848390384700439907448862994500390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P07LogArgument = N3.frac (648191445844153665031828729453123516412489) (397478848390384700439907448862994500390625) := rfl
  have hInt23 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (648191445844153665031828729453123516412489 : Int) * 397478848390384700439907448862994500390625 = (648191445844153665031828729453123516412489 : Int) * 397478848390384700439907448862994500390625 := rfl
  have hBridge26 : ((q11EdgeS003G001082P07U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P07AtanArgument_exact : q11EdgeS003G001082P07U / q11EdgeS003G001082Y = q11EdgeS003G001082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P07U = N3.frac (793913382118616212067) (630459236105225680625) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (630459236105225680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133764672231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (793913382118616212067 : Int) * 1008734777768361089 * (133764672231250000000 : Int) = (793913382118616212067 : Int) * 630459236105225680625 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P07U / q11EdgeS003G001082Y) = N3.frac (793913382118616212067) (133764672231250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P07AtanArgument = N3.frac (793913382118616212067) (133764672231250000000) := rfl
  have hInt10 : (133764672231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (133764672231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793913382118616212067 : Int) * 133764672231250000000 = (793913382118616212067 : Int) * 133764672231250000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P07U / q11EdgeS003G001082Y) = q11EdgeS003G001082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P07LogK : Int := 1
def q11EdgeS003G001082P07LogDown : Rat := ((56032386583 : Rat) / 68719476736)
def q11EdgeS003G001082P07LogUp : Rat := ((896518185329 : Rat) / 1099511627776)
def q11EdgeS003G001082P07LogY : Rat := ((-12687090153 : Rat) / 124751863319)
theorem q11EdgeS003G001082P07LogK_exact : logRed q11EdgeS003G001082P07LogArgument = q11EdgeS003G001082P07LogK := by
  have hBridge1 : q11EdgeS003G001082P07LogArgument = N3.frac (648191445844153665031828729453123516412489) (397478848390384700439907448862994500390625) := rfl
  have hInt2 : (397478848390384700439907448862994500390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-44279048309139246611682245155359188368466 : Int) * 648191445844153665031828729453123516412489 + (72208371490286326904696023241280432317123 : Int) * 397478848390384700439907448862994500390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P07LogArgument.num = (648191445844153665031828729453123516412489 : Int) ∧ q11EdgeS003G001082P07LogArgument.den = (397478848390384700439907448862994500390625 : Nat) := N3.canonical hInt2 (-44279048309139246611682245155359188368466) (72208371490286326904696023241280432317123) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 648191445844153665031828729453123516412489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (648191445844153665031828729453123516412489 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 648191445844153665031828729453123516412489 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397478848390384700439907448862994500390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397478848390384700439907448862994500390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397478848390384700439907448862994500390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (648191445844153665031828729453123516412489 : Int) * 1 * (397478848390384700439907448862994500390625 : Int) = (648191445844153665031828729453123516412489 : Int) * 397478848390384700439907448862994500390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P07LogArgument / pow2z (0 : Int)) = N3.frac (648191445844153665031828729453123516412489) (397478848390384700439907448862994500390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (397478848390384700439907448862994500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397478848390384700439907448862994500390624 rfl
  have hInt41 : (4 : Int) * 397478848390384700439907448862994500390625 < (648191445844153665031828729453123516412489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354658943970922193335856392907392547674966 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G001082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 648191445844153665031828729453123516412489 : Int) - (Nat.log2 397478848390384700439907448862994500390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G001082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G001082P07LogDown_exact : rdn (q11EdgeS003G001082P07LogArgument / pow2z q11EdgeS003G001082P07LogK) = q11EdgeS003G001082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogArgument = N3.frac (648191445844153665031828729453123516412489) (397478848390384700439907448862994500390625) := rfl
  have hInt10 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794957696780769400879814897725989000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648191445844153665031828729453123516412489 : Int) * 1 * (794957696780769400879814897725989000781250 : Int) = (648191445844153665031828729453123516412489 : Int) * 397478848390384700439907448862994500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P07LogArgument / pow2z q11EdgeS003G001082P07LogK) = N3.frac (648191445844153665031828729453123516412489) (794957696780769400879814897725989000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794957696780769400879814897725989000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896518185328 : Int) * 794957696780769400879814897725989000781250 ≤ (648191445844153665031828729453123516412489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162495927820838437202179053786607958194464 rfl
  have hInt18 : (648191445844153665031828729453123516412489 : Int) * 1099511627776 < ((896518185328 : Int)+1) * 794957696780769400879814897725989000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632461768959930963677635843939381042586785 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P07LogArgument / pow2z q11EdgeS003G001082P07LogK)) = N3.frac (896518185328) 1099511627776 := root129_rdn_cert (896518185328 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P07LogDown = N3.frac (56032386583) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896518185328 : Int) * 68719476736 = (56032386583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P07LogArgument / pow2z q11EdgeS003G001082P07LogK)) = q11EdgeS003G001082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P07LogUp_exact : rup (q11EdgeS003G001082P07LogArgument / pow2z q11EdgeS003G001082P07LogK) = q11EdgeS003G001082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogArgument = N3.frac (648191445844153665031828729453123516412489) (397478848390384700439907448862994500390625) := rfl
  have hInt10 : (397478848390384700439907448862994500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794957696780769400879814897725989000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648191445844153665031828729453123516412489 : Int) * 1 * (794957696780769400879814897725989000781250 : Int) = (648191445844153665031828729453123516412489 : Int) * 397478848390384700439907448862994500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P07LogArgument / pow2z q11EdgeS003G001082P07LogK) = N3.frac (648191445844153665031828729453123516412489) (794957696780769400879814897725989000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794957696780769400879814897725989000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896518185329 : Int)-1) * 794957696780769400879814897725989000781250 < (648191445844153665031828729453123516412489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162495927820838437202179053786607958194463 rfl
  have hInt18 : (648191445844153665031828729453123516412489 : Int) * 1099511627776 ≤ (896518185329 : Int) * 794957696780769400879814897725989000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 632461768959930963677635843939381042586786 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P07LogArgument / pow2z q11EdgeS003G001082P07LogK)) = N3.frac (896518185329) 1099511627776 := root129_rup_cert (896518185329 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P07LogUp = N3.frac (896518185329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896518185329 : Int) * 1099511627776 = (896518185329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P07LogArgument / pow2z q11EdgeS003G001082P07LogK)) = q11EdgeS003G001082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P07LogY_exact : logCoordinate q11EdgeS003G001082P07LogDown = q11EdgeS003G001082P07LogY := by
  have hBridge1 : q11EdgeS003G001082P07LogDown = N3.frac (56032386583) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56032386583 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12687090153 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P07LogDown - (1 : Rat)) = N3.frac (-12687090153) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56032386583 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (124751863319 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P07LogDown + (1 : Rat)) = N3.frac (124751863319) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12687090153 : Int) * 68719476736 * (124751863319 : Int) = (-12687090153 : Int) * 68719476736 * (124751863319 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P07LogDown - (1 : Rat)) / (q11EdgeS003G001082P07LogDown + (1 : Rat))) = N3.frac (-12687090153) (124751863319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P07LogDown = ((q11EdgeS003G001082P07LogDown - (1 : Rat)) / (q11EdgeS003G001082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P07LogDown = N3.frac (-12687090153) (124751863319) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt23 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12687090153 : Int) * 124751863319 = (-12687090153 : Int) * 124751863319 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P07LogDown = q11EdgeS003G001082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P07LogH0 : Rat := ((352724103879497447294255263638829834594459783282891859860230296098009804236928137022618816414805479739767181329612 : Rat) / 351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385)
def q11EdgeS003G001082P07LogH1 : Rat := ((22727084114472244411458480748633669042977651042050911645760334649886069204690771498995447009 : Rat) / 67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355)
def q11EdgeS003G001082P07LogH2 : Rat := ((292412138911711847413584620571700419392310596010558702333698682492512 : Rat) / 1451252483115135654803349113847970362233158819001364505258951488491185)
def q11EdgeS003G001082P07LogH3 : Rat := ((2685899582935515191548903167409902135559715095 : Rat) / 18650002286437360597480251357045893570077422317)
def q11EdgeS003G001082P07LogH4 : Rat := ((172641961726140180724052 : Rat) / 1540739712754683311880339)
def q11EdgeS003G001082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P07LogP1 : Rat := ((160962256550349563409 : Rat) / 15563027401562457695761)
def q11EdgeS003G001082P07LogP2 : Rat := ((25908848033780550932740023352476911701281 : Rat) / 242207821901783903863379887753842773637369121)
def q11EdgeS003G001082P07LogP3 : Rat := ((4170346644137404890877992709856326471487120723488641776026929 : Rat) / 3769486969130222480008698997007715226579633296107440273399873996081)
def q11EdgeS003G001082P07LogP4 : Rat := ((671268406437534320086364598430992319278800711296590347783591421398642737777040961 : Rat) / 58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641)
def q11EdgeS003G001082P07LogP5 : Rat := ((108048877451142721651679538691970999950278284794424172698268627183595219991389708967730980070259796049 : Rat) / 912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801)
def q11EdgeS003G001082P07LogP6 : Rat := ((17391791132268114787103326326048786729277443304645825803111632287542569261323806739870044822766372229178085444772533171041 : Rat) / 14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561)
theorem q11EdgeS003G001082P07LogH6_exact : hsum (q11EdgeS003G001082P07LogY ^ 2) 6 0 = q11EdgeS003G001082P07LogH6 := by
  have hBridge1 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt2 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge6 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge8 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P07LogH5_exact : hsum (q11EdgeS003G001082P07LogY ^ 2) 5 1 = q11EdgeS003G001082P07LogH5 := by
  have hBridge1 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt2 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge6 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge8 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (160962256550349563409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15563027401562457695761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH6)) = q11EdgeS003G001082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 5 0 q11EdgeS003G001082P07LogH6 q11EdgeS003G001082P07LogH5 q11EdgeS003G001082P07LogH6_exact hBridge32
theorem q11EdgeS003G001082P07LogH4_exact : hsum (q11EdgeS003G001082P07LogY ^ 2) 4 2 = q11EdgeS003G001082P07LogH4 := by
  have hBridge1 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt2 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge6 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge8 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogH4 = N3.frac (172641961726140180724052) (1540739712754683311880339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171193301417187034653371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (160962256550349563409 : Int) * (1 : Int) * (171193301417187034653371 : Int) = (160962256550349563409 : Int) * 15563027401562457695761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH5) = N3.frac (160962256550349563409) (171193301417187034653371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171193301417187034653371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1540739712754683311880339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171193301417187034653371 + (160962256550349563409 : Int) * 9) * (1540739712754683311880339 : Int) = (172641961726140180724052 : Int) * 9 * 171193301417187034653371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH5)) = N3.frac (172641961726140180724052) (1540739712754683311880339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1540739712754683311880339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1540739712754683311880339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172641961726140180724052 : Int) * 1540739712754683311880339 = (172641961726140180724052 : Int) * 1540739712754683311880339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH5)) = q11EdgeS003G001082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 4 1 q11EdgeS003G001082P07LogH5 q11EdgeS003G001082P07LogH4 q11EdgeS003G001082P07LogH5_exact hBridge32
theorem q11EdgeS003G001082P07LogH3_exact : hsum (q11EdgeS003G001082P07LogY ^ 2) 3 3 = q11EdgeS003G001082P07LogH3 := by
  have hBridge1 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt2 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge6 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge8 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogH3 = N3.frac (2685899582935515191548903167409902135559715095) (18650002286437360597480251357045893570077422317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P07LogH4 = N3.frac (172641961726140180724052) (1540739712754683311880339) := rfl
  have hInt19 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1540739712754683311880339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2664286040919622942497178765292270510011060331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (160962256550349563409 : Int) * (172641961726140180724052 : Int) * (2664286040919622942497178765292270510011060331 : Int) = (3087648859413178435960628873947375078379252 : Int) * 15563027401562457695761 * 1540739712754683311880339 := rfl
  have hBridge23 : ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH4) = N3.frac (3087648859413178435960628873947375078379252) (2664286040919622942497178765292270510011060331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2664286040919622942497178765292270510011060331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18650002286437360597480251357045893570077422317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2664286040919622942497178765292270510011060331 + (3087648859413178435960628873947375078379252 : Int) * 7) * (18650002286437360597480251357045893570077422317 : Int) = (2685899582935515191548903167409902135559715095 : Int) * 7 * 2664286040919622942497178765292270510011060331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH4)) = N3.frac (2685899582935515191548903167409902135559715095) (18650002286437360597480251357045893570077422317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18650002286437360597480251357045893570077422317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18650002286437360597480251357045893570077422317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2685899582935515191548903167409902135559715095 : Int) * 18650002286437360597480251357045893570077422317 = (2685899582935515191548903167409902135559715095 : Int) * 18650002286437360597480251357045893570077422317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH4)) = q11EdgeS003G001082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 3 2 q11EdgeS003G001082P07LogH4 q11EdgeS003G001082P07LogH3 q11EdgeS003G001082P07LogH4_exact hBridge32
theorem q11EdgeS003G001082P07LogH2_exact : hsum (q11EdgeS003G001082P07LogY ^ 2) 2 4 = q11EdgeS003G001082P07LogH2 := by
  have hBridge1 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt2 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge6 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge8 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogH2 = N3.frac (292412138911711847413584620571700419392310596010558702333698682492512) (1451252483115135654803349113847970362233158819001364505258951488491185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P07LogH3 = N3.frac (2685899582935515191548903167409902135559715095) (18650002286437360597480251357045893570077422317) := rfl
  have hInt19 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18650002286437360597480251357045893570077422317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (290250496623027130960669822769594072446631763800272901051790297698237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (160962256550349563409 : Int) * (2685899582935515191548903167409902135559715095 : Int) * (290250496623027130960669822769594072446631763800272901051790297698237 : Int) = (432328457736943290582959560421269389135766442057160256381676958855 : Int) * 15563027401562457695761 * 18650002286437360597480251357045893570077422317 := rfl
  have hBridge23 : ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH3) = N3.frac (432328457736943290582959560421269389135766442057160256381676958855) (290250496623027130960669822769594072446631763800272901051790297698237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290250496623027130960669822769594072446631763800272901051790297698237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1451252483115135654803349113847970362233158819001364505258951488491185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 290250496623027130960669822769594072446631763800272901051790297698237 + (432328457736943290582959560421269389135766442057160256381676958855 : Int) * 5) * (1451252483115135654803349113847970362233158819001364505258951488491185 : Int) = (292412138911711847413584620571700419392310596010558702333698682492512 : Int) * 5 * 290250496623027130960669822769594072446631763800272901051790297698237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH3)) = N3.frac (292412138911711847413584620571700419392310596010558702333698682492512) (1451252483115135654803349113847970362233158819001364505258951488491185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1451252483115135654803349113847970362233158819001364505258951488491185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1451252483115135654803349113847970362233158819001364505258951488491185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (292412138911711847413584620571700419392310596010558702333698682492512 : Int) * 1451252483115135654803349113847970362233158819001364505258951488491185 = (292412138911711847413584620571700419392310596010558702333698682492512 : Int) * 1451252483115135654803349113847970362233158819001364505258951488491185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH3)) = q11EdgeS003G001082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 2 3 q11EdgeS003G001082P07LogH3 q11EdgeS003G001082P07LogH2 q11EdgeS003G001082P07LogH3_exact hBridge32
theorem q11EdgeS003G001082P07LogH1_exact : hsum (q11EdgeS003G001082P07LogY ^ 2) 1 5 = q11EdgeS003G001082P07LogH1 := by
  have hBridge1 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt2 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge6 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge8 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogH1 = N3.frac (22727084114472244411458480748633669042977651042050911645760334649886069204690771498995447009) (67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P07LogH2 = N3.frac (292412138911711847413584620571700419392310596010558702333698682492512) (1451252483115135654803349113847970362233158819001364505258951488491185) := rfl
  have hInt19 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1451252483115135654803349113847970362233158819001364505258951488491185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22585882161306414161156968285048656949831116916911318259297734158660851922795818025660366785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (160962256550349563409 : Int) * (292412138911711847413584620571700419392310596010558702333698682492512 : Int) * (22585882161306414161156968285048656949831116916911318259297734158660851922795818025660366785 : Int) = (47067317721943416767170821195004031048844708379864462154200163741739093964984491111693408 : Int) * 15563027401562457695761 * 1451252483115135654803349113847970362233158819001364505258951488491185 := rfl
  have hBridge23 : ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH2) = N3.frac (47067317721943416767170821195004031048844708379864462154200163741739093964984491111693408) (22585882161306414161156968285048656949831116916911318259297734158660851922795818025660366785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22585882161306414161156968285048656949831116916911318259297734158660851922795818025660366785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22585882161306414161156968285048656949831116916911318259297734158660851922795818025660366785 + (47067317721943416767170821195004031048844708379864462154200163741739093964984491111693408 : Int) * 3) * (67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355 : Int) = (22727084114472244411458480748633669042977651042050911645760334649886069204690771498995447009 : Int) * 3 * 22585882161306414161156968285048656949831116916911318259297734158660851922795818025660366785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH2)) = N3.frac (22727084114472244411458480748633669042977651042050911645760334649886069204690771498995447009) (67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22727084114472244411458480748633669042977651042050911645760334649886069204690771498995447009 : Int) * 67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355 = (22727084114472244411458480748633669042977651042050911645760334649886069204690771498995447009 : Int) * 67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH2)) = q11EdgeS003G001082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 1 4 q11EdgeS003G001082P07LogH2 q11EdgeS003G001082P07LogH1 q11EdgeS003G001082P07LogH2_exact hBridge32
theorem q11EdgeS003G001082P07LogH0_exact : hsum (q11EdgeS003G001082P07LogY ^ 2) 0 6 = q11EdgeS003G001082P07LogH0 := by
  have hBridge1 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt2 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge6 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge8 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P07LogH0 = N3.frac (352724103879497447294255263638829834594459783282891859860230296098009804236928137022618816414805479739767181329612) (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P07LogH1 = N3.frac (22727084114472244411458480748633669042977651042050911645760334649886069204690771498995447009) (67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355) := rfl
  have hInt19 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (160962256550349563409 : Int) * (22727084114472244411458480748633669042977651042050911645760334649886069204690771498995447009 : Int) * (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 : Int) = (1219400914625018509937056133975719774552004966796604904565109808251755227524561807083844944540205682493981631227 : Int) * 15563027401562457695761 * 67757646483919242483470904855145970849493350750733954777893202475982555768387454076981100355 := rfl
  have hBridge23 : ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH1) = N3.frac (1219400914625018509937056133975719774552004966796604904565109808251755227524561807083844944540205682493981631227) (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 + (1219400914625018509937056133975719774552004966796604904565109808251755227524561807083844944540205682493981631227 : Int) * 1) * (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 : Int) = (352724103879497447294255263638829834594459783282891859860230296098009804236928137022618816414805479739767181329612 : Int) * 1 * 351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH1)) = N3.frac (352724103879497447294255263638829834594459783282891859860230296098009804236928137022618816414805479739767181329612) (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352724103879497447294255263638829834594459783282891859860230296098009804236928137022618816414805479739767181329612 : Int) * 351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 = (352724103879497447294255263638829834594459783282891859860230296098009804236928137022618816414805479739767181329612 : Int) * 351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P07LogY ^ 2) * q11EdgeS003G001082P07LogH1)) = q11EdgeS003G001082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 0 5 q11EdgeS003G001082P07LogH1 q11EdgeS003G001082P07LogH0 q11EdgeS003G001082P07LogH1_exact hBridge32
theorem q11EdgeS003G001082P07LogP0_exact : (q11EdgeS003G001082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P07LogP0 := by
  have hBridge1 : q11EdgeS003G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P07LogP1_exact : (q11EdgeS003G001082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P07LogP1 := by
  have hBridge1 : q11EdgeS003G001082P07LogP1 = N3.frac (160962256550349563409) (15563027401562457695761) := rfl
  have hBridge2 : q11EdgeS003G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt4 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge8 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge10 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (160962256550349563409 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 1 * 15563027401562457695761 := rfl
  have hBridge15 : (q11EdgeS003G001082P07LogP0 * (q11EdgeS003G001082P07LogY ^ 2)) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160962256550349563409 : Int) * 15563027401562457695761 = (160962256550349563409 : Int) * 15563027401562457695761 := rfl
  have hBridge19 : (q11EdgeS003G001082P07LogP0 * (q11EdgeS003G001082P07LogY ^ 2)) = q11EdgeS003G001082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 0 q11EdgeS003G001082P07LogP0 q11EdgeS003G001082P07LogP1 q11EdgeS003G001082P07LogP0_exact hBridge19
theorem q11EdgeS003G001082P07LogP2_exact : (q11EdgeS003G001082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P07LogP2 := by
  have hBridge1 : q11EdgeS003G001082P07LogP2 = N3.frac (25908848033780550932740023352476911701281) (242207821901783903863379887753842773637369121) := rfl
  have hBridge2 : q11EdgeS003G001082P07LogP1 = N3.frac (160962256550349563409) (15563027401562457695761) := rfl
  have hBridge3 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt4 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge8 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge10 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge9.trans hBridge8
  have hInt11 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242207821901783903863379887753842773637369121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160962256550349563409 : Int) * (160962256550349563409 : Int) * (242207821901783903863379887753842773637369121 : Int) = (25908848033780550932740023352476911701281 : Int) * 15563027401562457695761 * 15563027401562457695761 := rfl
  have hBridge15 : (q11EdgeS003G001082P07LogP1 * (q11EdgeS003G001082P07LogY ^ 2)) = N3.frac (25908848033780550932740023352476911701281) (242207821901783903863379887753842773637369121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242207821901783903863379887753842773637369121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242207821901783903863379887753842773637369121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25908848033780550932740023352476911701281 : Int) * 242207821901783903863379887753842773637369121 = (25908848033780550932740023352476911701281 : Int) * 242207821901783903863379887753842773637369121 := rfl
  have hBridge19 : (q11EdgeS003G001082P07LogP1 * (q11EdgeS003G001082P07LogY ^ 2)) = q11EdgeS003G001082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 1 q11EdgeS003G001082P07LogP1 q11EdgeS003G001082P07LogP2 q11EdgeS003G001082P07LogP1_exact hBridge19
theorem q11EdgeS003G001082P07LogP3_exact : (q11EdgeS003G001082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P07LogP3 := by
  have hBridge1 : q11EdgeS003G001082P07LogP3 = N3.frac (4170346644137404890877992709856326471487120723488641776026929) (3769486969130222480008698997007715226579633296107440273399873996081) := rfl
  have hBridge2 : q11EdgeS003G001082P07LogP2 = N3.frac (25908848033780550932740023352476911701281) (242207821901783903863379887753842773637369121) := rfl
  have hBridge3 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt4 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge8 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge10 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge9.trans hBridge8
  have hInt11 : (242207821901783903863379887753842773637369121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3769486969130222480008698997007715226579633296107440273399873996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25908848033780550932740023352476911701281 : Int) * (160962256550349563409 : Int) * (3769486969130222480008698997007715226579633296107440273399873996081 : Int) = (4170346644137404890877992709856326471487120723488641776026929 : Int) * 242207821901783903863379887753842773637369121 * 15563027401562457695761 := rfl
  have hBridge15 : (q11EdgeS003G001082P07LogP2 * (q11EdgeS003G001082P07LogY ^ 2)) = N3.frac (4170346644137404890877992709856326471487120723488641776026929) (3769486969130222480008698997007715226579633296107440273399873996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3769486969130222480008698997007715226579633296107440273399873996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3769486969130222480008698997007715226579633296107440273399873996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4170346644137404890877992709856326471487120723488641776026929 : Int) * 3769486969130222480008698997007715226579633296107440273399873996081 = (4170346644137404890877992709856326471487120723488641776026929 : Int) * 3769486969130222480008698997007715226579633296107440273399873996081 := rfl
  have hBridge19 : (q11EdgeS003G001082P07LogP2 * (q11EdgeS003G001082P07LogY ^ 2)) = q11EdgeS003G001082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 2 q11EdgeS003G001082P07LogP2 q11EdgeS003G001082P07LogP3 q11EdgeS003G001082P07LogP2_exact hBridge19
theorem q11EdgeS003G001082P07LogP4_exact : (q11EdgeS003G001082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P07LogP4 := by
  have hBridge1 : q11EdgeS003G001082P07LogP4 = N3.frac (671268406437534320086364598430992319278800711296590347783591421398642737777040961) (58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641) := rfl
  have hBridge2 : q11EdgeS003G001082P07LogP3 = N3.frac (4170346644137404890877992709856326471487120723488641776026929) (3769486969130222480008698997007715226579633296107440273399873996081) := rfl
  have hBridge3 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt4 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge8 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge10 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge9.trans hBridge8
  have hInt11 : (3769486969130222480008698997007715226579633296107440273399873996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4170346644137404890877992709856326471487120723488641776026929 : Int) * (160962256550349563409 : Int) * (58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641 : Int) = (671268406437534320086364598430992319278800711296590347783591421398642737777040961 : Int) * 3769486969130222480008698997007715226579633296107440273399873996081 * 15563027401562457695761 := rfl
  have hBridge15 : (q11EdgeS003G001082P07LogP3 * (q11EdgeS003G001082P07LogY ^ 2)) = N3.frac (671268406437534320086364598430992319278800711296590347783591421398642737777040961) (58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (671268406437534320086364598430992319278800711296590347783591421398642737777040961 : Int) * 58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641 = (671268406437534320086364598430992319278800711296590347783591421398642737777040961 : Int) * 58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641 := rfl
  have hBridge19 : (q11EdgeS003G001082P07LogP3 * (q11EdgeS003G001082P07LogY ^ 2)) = q11EdgeS003G001082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 3 q11EdgeS003G001082P07LogP3 q11EdgeS003G001082P07LogP4 q11EdgeS003G001082P07LogP3_exact hBridge19
theorem q11EdgeS003G001082P07LogP5_exact : (q11EdgeS003G001082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P07LogP5 := by
  have hBridge1 : q11EdgeS003G001082P07LogP5 = N3.frac (108048877451142721651679538691970999950278284794424172698268627183595219991389708967730980070259796049) (912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801) := rfl
  have hBridge2 : q11EdgeS003G001082P07LogP4 = N3.frac (671268406437534320086364598430992319278800711296590347783591421398642737777040961) (58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641) := rfl
  have hBridge3 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt4 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge8 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge10 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge9.trans hBridge8
  have hInt11 : (58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (671268406437534320086364598430992319278800711296590347783591421398642737777040961 : Int) * (160962256550349563409 : Int) * (912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801 : Int) = (108048877451142721651679538691970999950278284794424172698268627183595219991389708967730980070259796049 : Int) * 58664628990406270548459657883243264804756147836133294179994114697820394604664462404312641 * 15563027401562457695761 := rfl
  have hBridge15 : (q11EdgeS003G001082P07LogP4 * (q11EdgeS003G001082P07LogY ^ 2)) = N3.frac (108048877451142721651679538691970999950278284794424172698268627183595219991389708967730980070259796049) (912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108048877451142721651679538691970999950278284794424172698268627183595219991389708967730980070259796049 : Int) * 912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801 = (108048877451142721651679538691970999950278284794424172698268627183595219991389708967730980070259796049 : Int) * 912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801 := rfl
  have hBridge19 : (q11EdgeS003G001082P07LogP4 * (q11EdgeS003G001082P07LogY ^ 2)) = q11EdgeS003G001082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 4 q11EdgeS003G001082P07LogP4 q11EdgeS003G001082P07LogP5 q11EdgeS003G001082P07LogP4_exact hBridge19
theorem q11EdgeS003G001082P07LogP6_exact : (q11EdgeS003G001082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P07LogP6 := by
  have hBridge1 : q11EdgeS003G001082P07LogP6 = N3.frac (17391791132268114787103326326048786729277443304645825803111632287542569261323806739870044822766372229178085444772533171041) (14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561) := rfl
  have hBridge2 : q11EdgeS003G001082P07LogP5 = N3.frac (108048877451142721651679538691970999950278284794424172698268627183595219991389708967730980070259796049) (912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801) := rfl
  have hBridge3 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hInt4 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge8 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge10 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge9.trans hBridge8
  have hInt11 : (912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108048877451142721651679538691970999950278284794424172698268627183595219991389708967730980070259796049 : Int) * (160962256550349563409 : Int) * (14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561 : Int) = (17391791132268114787103326326048786729277443304645825803111632287542569261323806739870044822766372229178085444772533171041 : Int) * 912999228480188126712514824687932765765994229392455207677052431921449477946502792767623302520169543005904414801 * 15563027401562457695761 := rfl
  have hBridge15 : (q11EdgeS003G001082P07LogP5 * (q11EdgeS003G001082P07LogY ^ 2)) = N3.frac (17391791132268114787103326326048786729277443304645825803111632287542569261323806739870044822766372229178085444772533171041) (14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17391791132268114787103326326048786729277443304645825803111632287542569261323806739870044822766372229178085444772533171041 : Int) * 14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561 = (17391791132268114787103326326048786729277443304645825803111632287542569261323806739870044822766372229178085444772533171041 : Int) * 14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561 := rfl
  have hBridge19 : (q11EdgeS003G001082P07LogP5 * (q11EdgeS003G001082P07LogY ^ 2)) = q11EdgeS003G001082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07LogY ^ 2) 5 q11EdgeS003G001082P07LogP5 q11EdgeS003G001082P07LogP6 q11EdgeS003G001082P07LogP5_exact hBridge19
def q11EdgeS003G001082P07LogPositive : QI := ⟨((134427493585 : Rat) / 274877906944), ((537709974343 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P07LogPositive_exact : logPos q11EdgeS003G001082P07LogArgument q11EdgeS003G001082P07LogK = q11EdgeS003G001082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P07LogArgument q11EdgeS003G001082P07LogK q11EdgeS003G001082P07LogDown q11EdgeS003G001082P07LogUp q11EdgeS003G001082P07LogY q11EdgeS003G001082P07LogH0 q11EdgeS003G001082P07LogP6 q11EdgeS003G001082P07LogPositive
    q11EdgeS003G001082P07LogDown_exact q11EdgeS003G001082P07LogUp_exact q11EdgeS003G001082P07LogY_exact q11EdgeS003G001082P07LogH0_exact q11EdgeS003G001082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P07LogDown = N3.frac (56032386583) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G001082P07LogUp = N3.frac (896518185329) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P07LogY = N3.frac (-12687090153) (124751863319) := rfl
  have hBridge7 : q11EdgeS003G001082P07LogH0 = N3.frac (352724103879497447294255263638829834594459783282891859860230296098009804236928137022618816414805479739767181329612) (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385) := rfl
  have hBridge8 : q11EdgeS003G001082P07LogP6 = N3.frac (17391791132268114787103326326048786729277443304645825803111632287542569261323806739870044822766372229178085444772533171041) (14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56032386583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56032386582 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (124751863319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124751863318 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12687090153 : Int) * 1 < (0 : Int) * 124751863319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12687090152 rfl
  have hBridge16 : q11EdgeS003G001082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082P07LogY) = N3.frac (12687090153) (124751863319) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12687090153) (124751863319))
  have hInt18 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12687090153 : Int) * (352724103879497447294255263638829834594459783282891859860230296098009804236928137022618816414805479739767181329612 : Int) * (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 : Int) = (-4475042505055321162155582448780616942925989464842891328596583745937334510231788646188301924008793365416841208759485852510636 : Int) * 124751863319 * 351504702964872428784318207504854114819907778316095254955665186289758049009403575215534971470265274057273199698385 := rfl
  have hBridge22 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0) = N3.frac (-4475042505055321162155582448780616942925989464842891328596583745937334510231788646188301924008793365416841208759485852510636) (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4475042505055321162155582448780616942925989464842891328596583745937334510231788646188301924008793365416841208759485852510636 : Int) * (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 : Int) = (-8950085010110642324311164897561233885851978929685782657193167491874669020463577292376603848017586730833682417518971705021272 : Int) * 1 * 43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) = N3.frac (-8950085010110642324311164897561233885851978929685782657193167491874669020463577292376603848017586730833682417518971705021272) (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1772603219262024883585443126727052546087233198830560335407672634788699527305123934815736215090566311083459345745316227103301729104009787220523959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12687090153 : Int) * (17391791132268114787103326326048786729277443304645825803111632287542569261323806739870044822766372229178085444772533171041 : Int) * (1772603219262024883585443126727052546087233198830560335407672634788699527305123934815736215090566311083459345745316227103301729104009787220523959 : Int) = (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273 : Int) * 124751863319 * 14209032010442550843944265646027521088037410485377892838138415771975644933213487971082512429615939651626481897720986352967787603358561 := rfl
  have hBridge32 : ((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) = N3.frac (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273) (1772603219262024883585443126727052546087233198830560335407672634788699527305123934815736215090566311083459345745316227103301729104009787220523959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (124751863319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12687090153 : Int) * (-12687090153 : Int) * (15563027401562457695761 : Int) = (160962256550349563409 : Int) * 124751863319 * 124751863319 := rfl
  have hBridge37 : (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) = N3.frac (160962256550349563409) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082P07LogY ^ 2) = (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogY) := pow_two q11EdgeS003G001082P07LogY
  have hBridge39 : (q11EdgeS003G001082P07LogY ^ 2) = N3.frac (160962256550349563409) (15563027401562457695761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15563027401562457695761 - (160962256550349563409 : Int) * 1) * (15563027401562457695761 : Int) = (15402065145012108132352 : Int) * 1 * 15563027401562457695761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2)) = N3.frac (15402065145012108132352) (15563027401562457695761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1772603219262024883585443126727052546087233198830560335407672634788699527305123934815736215090566311083459345745316227103301729104009787220523959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15563027401562457695761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1754269883030014874663681826244934347432013641916132760876483083981561843898778273803801794774235831018963814453361231537915660007310684678258688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15402065145012108132352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273 : Int) * 15563027401562457695761 * (1754269883030014874663681826244934347432013641916132760876483083981561843898778273803801794774235831018963814453361231537915660007310684678258688 : Int) = (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273 : Int) * 1772603219262024883585443126727052546087233198830560335407672634788699527305123934815736215090566311083459345745316227103301729104009787220523959 * (15402065145012108132352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))) = N3.frac (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273) (1754269883030014874663681826244934347432013641916132760876483083981561843898778273803801794774235831018963814453361231537915660007310684678258688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1754269883030014874663681826244934347432013641916132760876483083981561843898778273803801794774235831018963814453361231537915660007310684678258688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273 : Int) * (877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344 : Int) = (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273 : Int) * 1 * 1754269883030014874663681826244934347432013641916132760876483083981561843898778273803801794774235831018963814453361231537915660007310684678258688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2)))) = N3.frac (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273) (877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G001082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G001082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G001082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((896518185329 : Int) * 68719476736 - (56032386583 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G001082P07LogUp - q11EdgeS003G001082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896518185328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56032386583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (896518185328 : Int) = (1 : Int) * 1099511627776 * (56032386583 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082P07LogUp - q11EdgeS003G001082P07LogDown) / q11EdgeS003G001082P07LogDown) = N3.frac (1) (896518185328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8950085010110642324311164897561233885851978929685782657193167491874669020463577292376603848017586730833682417518971705021272 : Int) * 877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344 - (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273 : Int) * 43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815) * (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) = (-68924896189645183495826059094324397150729852925412646920966883975212151971758228672103375540248057734099689424375842459725064992723774684481515977 : Int) * 43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 * 877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) = N3.frac (-68924896189645183495826059094324397150729852925412646920966883975212151971758228672103375540248057734099689424375842459725064992723774684481515977) (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-68924896189645183495826059094324397150729852925412646920966883975212151971758228672103375540248057734099689424375842459725064992723774684481515977 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440) * (32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 : Int) = (15749816351683110161290543373967643060303127888482142978265029163341979283119907383757282847848991091043836818728961398944809686096521371379675043587124158182023 : Int) * 337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) + ((q11EdgeS003G001082P07LogK : Rat) * L2.lo)) = N3.frac (15749816351683110161290543373967643060303127888482142978265029163341979283119907383757282847848991091043836818728961398944809686096521371379675043587124158182023) (32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8950085010110642324311164897561233885851978929685782657193167491874669020463577292376603848017586730833682417518971705021272 : Int) * 877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344 + (220651222017231519671332302824759229510612927755387835699210906755038195043661752233880278170587871328337947129766230919180135859273 : Int) * 43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815) * (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) = (-68924896189475282054872790824177471277554788318689474966595235341723759573556849261919755991027969919908336763453022240435144994916005979869875767 : Int) * 43850866660259459293972826353248640561047867460674467224013600724746568859601218160998354726323097941865022786614717545039815 * 877134941515007437331840913122467173716006820958066380438241541990780921949389136901900897387117915509481907226680615768957830003655342339129344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) = N3.frac (-68924896189475282054872790824177471277554788318689474966595235341723759573556849261919755991027969919908336763453022240435144994916005979869875767) (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896518185328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-68924896189475282054872790824177471277554788318689474966595235341723759573556849261919755991027969919908336763453022240435144994916005979869875767 : Int) * 896518185328 + (1 : Int) * 337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440) * (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) = (-68924896189098605978458648583092958199355008609557155602126956536065034931612872439639357495821471527389607291473591876205534998099559154984095287 : Int) * 337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 * 896518185328 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) + ((q11EdgeS003G001082P07LogUp - q11EdgeS003G001082P07LogDown) / q11EdgeS003G001082P07LogDown)) = N3.frac (-68924896189098605978458648583092958199355008609557155602126956536065034931612872439639357495821471527389607291473591876205534998099559154984095287) (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-68924896189098605978458648583092958199355008609557155602126956536065034931612872439639357495821471527389607291473591876205534998099559154984095287 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440) * (32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 : Int) = (15749816351735235855346587710640875788760350165876212762498178698064877060354373862689708222774328026508439668536346937140484632777209043667470058402588874788217 : Int) * 337696952483277863372758751552149861880662626068855556468722993666450654950514817707231845494040397471150534282272037071048764551407306800564797440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) + ((q11EdgeS003G001082P07LogUp - q11EdgeS003G001082P07LogDown) / q11EdgeS003G001082P07LogDown)) + ((q11EdgeS003G001082P07LogK : Rat) * L2.hi)) = N3.frac (15749816351735235855346587710640875788760350165876212762498178698064877060354373862689708222774328026508439668536346937140484632777209043667470058402588874788217) (32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537709974340 : Int) * 32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 ≤ (15749816351683110161290543373967643060303127888482142978265029163341979283119907383757282847848991091043836818728961398944809686096521371379675043587124158182023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15314869691286415228227851810819371716863372721351848858210255170425372241567636323461449669946818648036827349861517406429483890877029159442633237329817630670848 rfl
  have hInt115 : (15749816351683110161290543373967643060303127888482142978265029163341979283119907383757282847848991091043836818728961398944809686096521371379675043587124158182023 : Int) * 1099511627776 < ((537709974340 : Int)+1) * 32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16890421339909975245401026930649998350796255771848029497647879448948965426900344796384116649904140888625325348872006636753725008755167915501366762670182369329151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) + ((q11EdgeS003G001082P07LogK : Rat) * L2.lo))) = N3.frac (537709974340) 1099511627776 := root129_rdn_cert (537709974340 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537709974343 : Int)-1) * 32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 < (15749816351735235855346587710640875788760350165876212762498178698064877060354373862689708222774328026508439668536346937140484632777209043667470058402588874788217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8217094349408710668182384201958894982547591606479436968884354078397170766529908775574625408185841795799443120722851947927976751822577687124280050900720934715391 rfl
  have hInt119 : (15749816351735235855346587710640875788760350165876212762498178698064877060354373862689708222774328026508439668536346937140484632777209043667470058402588874788217 : Int) * 1099511627776 ≤ (537709974343 : Int) * 32205291031196390473628878741469370067659628493199878355858134619374337668467981119845566319850959536662152698733524043183208899632197074944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23988196681787679805446494539510475085112036886720441386973780540977166901938072344270940911665117740862709578010672095255232147809619387819719949099279065284608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) + ((q11EdgeS003G001082P07LogUp - q11EdgeS003G001082P07LogDown) / q11EdgeS003G001082P07LogDown)) + ((q11EdgeS003G001082P07LogK : Rat) * L2.hi))) = N3.frac (537709974343) 1099511627776 := root129_rup_cert (537709974343 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082P07LogPositive.lo = N3.frac (134427493585) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G001082P07LogPositive.hi = N3.frac (537709974343) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537709974340 : Int) * 274877906944 = (134427493585 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) + ((q11EdgeS003G001082P07LogK : Rat) * L2.lo))) = q11EdgeS003G001082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537709974343 : Int) * 1099511627776 = (537709974343 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082P07LogY * q11EdgeS003G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P07LogY) * q11EdgeS003G001082P07LogP6) / ((1 : Rat) - (q11EdgeS003G001082P07LogY ^ 2))))) + ((q11EdgeS003G001082P07LogUp - q11EdgeS003G001082P07LogDown) / q11EdgeS003G001082P07LogDown)) + ((q11EdgeS003G001082P07LogK : Rat) * L2.hi))) = q11EdgeS003G001082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082P07LogValue : QI := ⟨((134427493585 : Rat) / 274877906944), ((537709974343 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G001082P07LogValue_exact : logI q11EdgeS003G001082P07LogArgument = q11EdgeS003G001082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P07LogArgument q11EdgeS003G001082P07LogK q11EdgeS003G001082P07LogPositive q11EdgeS003G001082P07LogValue q11EdgeS003G001082P07LogK_exact q11EdgeS003G001082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P07LogArgument = N3.frac (648191445844153665031828729453123516412489) (397478848390384700439907448862994500390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397478848390384700439907448862994500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397478848390384700439907448862994500390624 rfl
  have hInt7 : (0 : Int) * 397478848390384700439907448862994500390625 < (648191445844153665031828729453123516412489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648191445844153665031828729453123516412488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P07LogPositive.lo = N3.frac (134427493585) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G001082P07LogPositive.hi = N3.frac (537709974343) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G001082P07LogValue.lo = N3.frac (134427493585) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G001082P07LogValue.hi = N3.frac (537709974343) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (134427493585 : Int) * 274877906944 = (134427493585 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G001082P07LogPositive.lo = q11EdgeS003G001082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (537709974343 : Int) * 1099511627776 = (537709974343 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G001082P07LogPositive.hi = q11EdgeS003G001082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P07AtanMagnitude : Rat := ((793913382118616212067 : Rat) / 133764672231250000000)
def q11EdgeS003G001082P07AtanReduced : Rat := ((133764672231250000000 : Rat) / 793913382118616212067)
def q11EdgeS003G001082P07AtanRatio : Rat := ((-258854693193616212067 : Rat) / 3309418200705714848268)
def q11EdgeS003G001082P07AtanDown : Rat := ((-43000571069 : Rat) / 549755813888)
def q11EdgeS003G001082P07AtanUp : Rat := ((-86001142137 : Rat) / 1099511627776)
def q11EdgeS003G001082P07AtanIndex : Nat := 1
theorem q11EdgeS003G001082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P07AtanArgument = q11EdgeS003G001082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P07AtanArgument = N3.frac (793913382118616212067) (133764672231250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (133764672231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133764672231249999999 rfl
  have hInt5 : (0 : Int) * 133764672231250000000 ≤ (793913382118616212067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793913382118616212067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P07AtanMagnitude = N3.frac (793913382118616212067) (133764672231250000000) := rfl
  have hInt8 : (133764672231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133764672231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (793913382118616212067 : Int) * 133764672231250000000 = (793913382118616212067 : Int) * 133764672231250000000 := rfl
  have hBridge11 : q11EdgeS003G001082P07AtanArgument = q11EdgeS003G001082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P07AtanMagnitude = q11EdgeS003G001082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P07AtanMagnitude = N3.frac (793913382118616212067) (133764672231250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (133764672231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133764672231249999999 rfl
  have hInt5 : (1 : Int) * 133764672231250000000 < (793913382118616212067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660148709887366212066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (133764672231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 133764672231250000000 * (793913382118616212067 : Int) = (133764672231250000000 : Int) * 1 * (793913382118616212067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P07AtanMagnitude) = N3.frac (133764672231250000000) (793913382118616212067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P07AtanReduced = N3.frac (133764672231250000000) (793913382118616212067) := rfl
  have hInt14 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (133764672231250000000 : Int) * 793913382118616212067 = (133764672231250000000 : Int) * 793913382118616212067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P07AtanMagnitude) = q11EdgeS003G001082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P07AtanIndex_exact : atIdx q11EdgeS003G001082P07AtanReduced = q11EdgeS003G001082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P07AtanReduced = N3.frac (133764672231250000000) (793913382118616212067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (793913382118616212067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793913382118616212066 rfl
  have hInt12 : (1 : Int) * 793913382118616212067 ≤ (133764672231250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276203995731383787933 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G001082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (793913382118616212067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793913382118616212066 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (133764672231250000000 : Int) * 8 < (3 : Int) * 793913382118616212067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311622768505848636200 rfl
  have hBridge25 : q11EdgeS003G001082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G001082P07AtanIndex]
theorem q11EdgeS003G001082P07AtanRatio_exact : (q11EdgeS003G001082P07AtanReduced - (q11EdgeS003G001082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P07AtanReduced * ((q11EdgeS003G001082P07AtanIndex : Rat) / 4)) = q11EdgeS003G001082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P07AtanReduced = N3.frac (133764672231250000000) (793913382118616212067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G001082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G001082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G001082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3175653528474464848268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((133764672231250000000 : Int) * 4 - (1 : Int) * 793913382118616212067) * (3175653528474464848268 : Int) = (-258854693193616212067 : Int) * 793913382118616212067 * 4 := rfl
  have hBridge16 : (q11EdgeS003G001082P07AtanReduced - ((q11EdgeS003G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-258854693193616212067) (3175653528474464848268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133764672231250000000 : Int) * (1 : Int) * (793913382118616212067 : Int) = (33441168057812500000 : Int) * 793913382118616212067 * 4 := rfl
  have hBridge22 : (q11EdgeS003G001082P07AtanReduced * ((q11EdgeS003G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (33441168057812500000) (793913382118616212067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 793913382118616212067 + (33441168057812500000 : Int) * 1) * (793913382118616212067 : Int) = (827354550176428712067 : Int) * 1 * 793913382118616212067 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P07AtanReduced * ((q11EdgeS003G001082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (827354550176428712067) (793913382118616212067) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3175653528474464848268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (793913382118616212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3309418200705714848268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (827354550176428712067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-258854693193616212067 : Int) * 793913382118616212067 * (3309418200705714848268 : Int) = (-258854693193616212067 : Int) * 3175653528474464848268 * (827354550176428712067 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P07AtanReduced - ((q11EdgeS003G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P07AtanReduced * ((q11EdgeS003G001082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-258854693193616212067) (3309418200705714848268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P07AtanRatio = N3.frac (-258854693193616212067) (3309418200705714848268) := rfl
  have hInt35 : (3309418200705714848268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3309418200705714848268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-258854693193616212067 : Int) * 3309418200705714848268 = (-258854693193616212067 : Int) * 3309418200705714848268 := rfl
  have hBridge38 : ((q11EdgeS003G001082P07AtanReduced - ((q11EdgeS003G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P07AtanReduced * ((q11EdgeS003G001082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P07AtanDown_exact : rdn q11EdgeS003G001082P07AtanRatio = q11EdgeS003G001082P07AtanDown := by
  have hBridge1 : q11EdgeS003G001082P07AtanRatio = N3.frac (-258854693193616212067) (3309418200705714848268) := rfl
  have hInt2 : 0 < (3309418200705714848268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86001142138 : Int) * 3309418200705714848268 ≤ (-258854693193616212067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2206365313182987543992 rfl
  have hInt4 : (-258854693193616212067 : Int) * 1099511627776 < ((-86001142138 : Int)+1) * 3309418200705714848268 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103052887522727304275 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P07AtanRatio) = N3.frac (-86001142138) 1099511627776 := root129_rdn_cert (-86001142138 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86001142138 : Int) * 549755813888 = (-43000571069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P07AtanRatio) = q11EdgeS003G001082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P07AtanUp_exact : rup q11EdgeS003G001082P07AtanRatio = q11EdgeS003G001082P07AtanUp := by
  have hBridge1 : q11EdgeS003G001082P07AtanRatio = N3.frac (-258854693193616212067) (3309418200705714848268) := rfl
  have hInt2 : 0 < (3309418200705714848268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86001142137 : Int)-1) * 3309418200705714848268 < (-258854693193616212067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2206365313182987543991 rfl
  have hInt4 : (-258854693193616212067 : Int) * 1099511627776 ≤ (-86001142137 : Int) * 3309418200705714848268 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1103052887522727304276 rfl
  have hBridge5 : (rup q11EdgeS003G001082P07AtanRatio) = N3.frac (-86001142137) 1099511627776 := root129_rup_cert (-86001142137 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P07AtanUp = N3.frac (-86001142137) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86001142137 : Int) * 1099511627776 = (-86001142137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P07AtanRatio) = q11EdgeS003G001082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P07AtanH0 : Rat := ((8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G001082P07AtanH1 : Rat := ((9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G001082P07AtanH2 : Rat := ((19048431573502386849887087320362676461176808549211650643796823704262478717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G001082P07AtanH3 : Rat := ((9000226035029218172207731314180965141486771041519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G001082P07AtanH4 : Rat := ((3307904561929889152217135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G001082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P07AtanP1 : Rat := ((1849049112260119802761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G001082P07AtanP2 : Rat := ((3418982619549937124685346708252421543223121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G001082P07AtanP3 : Rat := ((6321866777511590164695890357769366976283902005742377470734837081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G001082P07AtanP4 : Rat := ((11689442152784550102986503320114972813710123525411757517504216009154477943241188980641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G001082P07AtanP5 : Rat := ((21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G001082P07AtanP6 : Rat := ((39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G001082P07AtanH6_exact : hsum (-q11EdgeS003G001082P07AtanDown ^ 2) 6 0 = q11EdgeS003G001082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge8 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (-1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P07AtanH5_exact : hsum (-q11EdgeS003G001082P07AtanDown ^ 2) 5 1 = q11EdgeS003G001082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge8 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (-1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1849049112260119802761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH6)) = q11EdgeS003G001082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P07AtanDown ^ 2) 5 0 q11EdgeS003G001082P07AtanH6 q11EdgeS003G001082P07AtanH5 q11EdgeS003G001082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3bb3024ca22959b9 : q11EdgeS003G001082P07AtanH4 = N3.frac (3307904561929889152217135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanH4_exact : hsum (-q11EdgeS003G001082P07AtanDown ^ 2) 4 2 = q11EdgeS003G001082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge8 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (-1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P07AtanH4 = N3.frac (3307904561929889152217135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3bb3024ca22959b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1849049112260119802761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1849049112260119802761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH5) = N3.frac (-1849049112260119802761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1849049112260119802761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307904561929889152217135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH5)) = N3.frac (3307904561929889152217135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307904561929889152217135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307904561929889152217135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH5)) = q11EdgeS003G001082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P07AtanDown ^ 2) 4 1 q11EdgeS003G001082P07AtanH5 q11EdgeS003G001082P07AtanH4 q11EdgeS003G001082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ffd71bfeddc2a3f : q11EdgeS003G001082P07AtanH3 = N3.frac (9000226035029218172207731314180965141486771041519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanH3_exact : hsum (-q11EdgeS003G001082P07AtanDown ^ 2) 3 3 = q11EdgeS003G001082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge8 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (-1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P07AtanH3 = N3.frac (9000226035029218172207731314180965141486771041519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5ffd71bfeddc2a3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P07AtanH4 = N3.frac (3307904561929889152217135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3bb3024ca22959b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1849049112260119802761 : Int) * (3307904561929889152217135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6116477993677662025366941178719434662044509735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH4) = N3.frac (-6116477993677662025366941178719434662044509735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6116477993677662025366941178719434662044509735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9000226035029218172207731314180965141486771041519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH4)) = N3.frac (9000226035029218172207731314180965141486771041519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9000226035029218172207731314180965141486771041519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9000226035029218172207731314180965141486771041519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH4)) = q11EdgeS003G001082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P07AtanDown ^ 2) 3 2 q11EdgeS003G001082P07AtanH4 q11EdgeS003G001082P07AtanH3 q11EdgeS003G001082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6b38a16cb484dcc1 : q11EdgeS003G001082P07AtanH2 = N3.frac (19048431573502386849887087320362676461176808549211650643796823704262478717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanH2_exact : hsum (-q11EdgeS003G001082P07AtanDown ^ 2) 2 4 = q11EdgeS003G001082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge8 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (-1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P07AtanH2 = N3.frac (19048431573502386849887087320362676461176808549211650643796823704262478717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6b38a16cb484dcc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P07AtanH3 = N3.frac (9000226035029218172207731314180965141486771041519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5ffd71bfeddc2a3f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1849049112260119802761 : Int) * (9000226035029218172207731314180965141486771041519 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16641859960211193776411185973847618603533104328932177422738688821833959 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH3) = N3.frac (-16641859960211193776411185973847618603533104328932177422738688821833959) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16641859960211193776411185973847618603533104328932177422738688821833959 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19048431573502386849887087320362676461176808549211650643796823704262478717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH3)) = N3.frac (19048431573502386849887087320362676461176808549211650643796823704262478717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19048431573502386849887087320362676461176808549211650643796823704262478717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19048431573502386849887087320362676461176808549211650643796823704262478717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH3)) = q11EdgeS003G001082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P07AtanDown ^ 2) 2 3 q11EdgeS003G001082P07AtanH3 q11EdgeS003G001082P07AtanH2 q11EdgeS003G001082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20aa1eebdf652eca : q11EdgeS003G001082P07AtanH1 = N3.frac (9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanH1_exact : hsum (-q11EdgeS003G001082P07AtanDown ^ 2) 1 5 = q11EdgeS003G001082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge8 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (-1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P07AtanH1 = N3.frac (9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_20aa1eebdf652eca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P07AtanH2 = N3.frac (19048431573502386849887087320362676461176808549211650643796823704262478717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6b38a16cb484dcc1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1849049112260119802761 : Int) * (19048431573502386849887087320362676461176808549211650643796823704262478717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-35221485490932225398470041851338415697375803742981179836735138306294755336698794662839000337637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH2) = N3.frac (-35221485490932225398470041851338415697375803742981179836735138306294755336698794662839000337637) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-35221485490932225398470041851338415697375803742981179836735138306294755336698794662839000337637 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH2)) = N3.frac (9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH2)) = q11EdgeS003G001082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P07AtanDown ^ 2) 1 4 q11EdgeS003G001082P07AtanH2 q11EdgeS003G001082P07AtanH1 q11EdgeS003G001082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c92fee1eea978580 : q11EdgeS003G001082P07AtanH0 = N3.frac (8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanH0_exact : hsum (-q11EdgeS003G001082P07AtanDown ^ 2) 0 6 = q11EdgeS003G001082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge8 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (-1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P07AtanH0 = N3.frac (8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c92fee1eea978580
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P07AtanH1 = N3.frac (9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_20aa1eebdf652eca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1849049112260119802761 : Int) * (9601751274230361310407194296530820538857794990483323309572768990735360648087675561886071977833243 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17754109669758123712060560978552663275015368506556414785526325533046217246392960043978309734773406545257248333308983923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH1) = N3.frac (-17754109669758123712060560978552663275015368506556414785526325533046217246392960043978309734773406545257248333308983923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17754109669758123712060560978552663275015368506556414785526325533046217246392960043978309734773406545257248333308983923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH1)) = N3.frac (8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P07AtanDown ^ 2)) * q11EdgeS003G001082P07AtanH1)) = q11EdgeS003G001082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P07AtanDown ^ 2) 0 5 q11EdgeS003G001082P07AtanH1 q11EdgeS003G001082P07AtanH0 q11EdgeS003G001082P07AtanH1_exact hBridge33
theorem q11EdgeS003G001082P07AtanP0_exact : (q11EdgeS003G001082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c38388208e59cefd : q11EdgeS003G001082P07AtanP1 = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanP1_exact : (q11EdgeS003G001082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P07AtanP1 = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c38388208e59cefd
  have hBridge2 : q11EdgeS003G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge10 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1849049112260119802761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P07AtanP0 * (q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1849049112260119802761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1849049112260119802761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P07AtanP0 * (q11EdgeS003G001082P07AtanDown ^ 2)) = q11EdgeS003G001082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07AtanDown ^ 2) 0 q11EdgeS003G001082P07AtanP0 q11EdgeS003G001082P07AtanP1 q11EdgeS003G001082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e9038205950f08f1 : q11EdgeS003G001082P07AtanP2 = N3.frac (3418982619549937124685346708252421543223121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanP2_exact : (q11EdgeS003G001082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P07AtanP2 = N3.frac (3418982619549937124685346708252421543223121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e9038205950f08f1
  have hBridge2 : q11EdgeS003G001082P07AtanP1 = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c38388208e59cefd
  have hBridge3 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge10 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1849049112260119802761 : Int) * (1849049112260119802761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3418982619549937124685346708252421543223121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P07AtanP1 * (q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (3418982619549937124685346708252421543223121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3418982619549937124685346708252421543223121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3418982619549937124685346708252421543223121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P07AtanP1 * (q11EdgeS003G001082P07AtanDown ^ 2)) = q11EdgeS003G001082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07AtanDown ^ 2) 1 q11EdgeS003G001082P07AtanP1 q11EdgeS003G001082P07AtanP2 q11EdgeS003G001082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_86882a70c8e42f31 : q11EdgeS003G001082P07AtanP3 = N3.frac (6321866777511590164695890357769366976283902005742377470734837081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanP3_exact : (q11EdgeS003G001082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P07AtanP3 = N3.frac (6321866777511590164695890357769366976283902005742377470734837081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86882a70c8e42f31
  have hBridge2 : q11EdgeS003G001082P07AtanP2 = N3.frac (3418982619549937124685346708252421543223121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e9038205950f08f1
  have hBridge3 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge10 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3418982619549937124685346708252421543223121 : Int) * (1849049112260119802761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6321866777511590164695890357769366976283902005742377470734837081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P07AtanP2 * (q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (6321866777511590164695890357769366976283902005742377470734837081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6321866777511590164695890357769366976283902005742377470734837081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6321866777511590164695890357769366976283902005742377470734837081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P07AtanP2 * (q11EdgeS003G001082P07AtanDown ^ 2)) = q11EdgeS003G001082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07AtanDown ^ 2) 2 q11EdgeS003G001082P07AtanP2 q11EdgeS003G001082P07AtanP3 q11EdgeS003G001082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_491336dd5aaf0585 : q11EdgeS003G001082P07AtanP4 = N3.frac (11689442152784550102986503320114972813710123525411757517504216009154477943241188980641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanP4_exact : (q11EdgeS003G001082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P07AtanP4 = N3.frac (11689442152784550102986503320114972813710123525411757517504216009154477943241188980641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_491336dd5aaf0585
  have hBridge2 : q11EdgeS003G001082P07AtanP3 = N3.frac (6321866777511590164695890357769366976283902005742377470734837081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86882a70c8e42f31
  have hBridge3 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge10 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6321866777511590164695890357769366976283902005742377470734837081 : Int) * (1849049112260119802761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11689442152784550102986503320114972813710123525411757517504216009154477943241188980641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P07AtanP3 * (q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (11689442152784550102986503320114972813710123525411757517504216009154477943241188980641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11689442152784550102986503320114972813710123525411757517504216009154477943241188980641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11689442152784550102986503320114972813710123525411757517504216009154477943241188980641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P07AtanP3 * (q11EdgeS003G001082P07AtanDown ^ 2)) = q11EdgeS003G001082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07AtanDown ^ 2) 3 q11EdgeS003G001082P07AtanP3 q11EdgeS003G001082P07AtanP4 q11EdgeS003G001082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_83370d473124a970 : q11EdgeS003G001082P07AtanP5 = N3.frac (21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanP5_exact : (q11EdgeS003G001082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P07AtanP5 = N3.frac (21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83370d473124a970
  have hBridge2 : q11EdgeS003G001082P07AtanP4 = N3.frac (11689442152784550102986503320114972813710123525411757517504216009154477943241188980641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_491336dd5aaf0585
  have hBridge3 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge10 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11689442152784550102986503320114972813710123525411757517504216009154477943241188980641 : Int) * (1849049112260119802761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P07AtanP4 * (q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P07AtanP4 * (q11EdgeS003G001082P07AtanDown ^ 2)) = q11EdgeS003G001082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07AtanDown ^ 2) 4 q11EdgeS003G001082P07AtanP4 q11EdgeS003G001082P07AtanP5 q11EdgeS003G001082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ca0e0dec2e3f264c : q11EdgeS003G001082P07AtanP6 = N3.frac (39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanP6_exact : (q11EdgeS003G001082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P07AtanP6 = N3.frac (39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ca0e0dec2e3f264c
  have hBridge2 : q11EdgeS003G001082P07AtanP5 = N3.frac (21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83370d473124a970
  have hBridge3 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43000571069 : Int) * (-43000571069 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1849049112260119802761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P07AtanDown ^ 2) = (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanDown) := pow_two q11EdgeS003G001082P07AtanDown
  have hBridge10 : (q11EdgeS003G001082P07AtanDown ^ 2) = N3.frac (1849049112260119802761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21614352635422296082415138911760613699768223702218074200159547404746826985060908259454249271487463567349801 : Int) * (1849049112260119802761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P07AtanP5 * (q11EdgeS003G001082P07AtanDown ^ 2)) = N3.frac (39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P07AtanP5 * (q11EdgeS003G001082P07AtanDown ^ 2)) = q11EdgeS003G001082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P07AtanDown ^ 2) 5 q11EdgeS003G001082P07AtanP5 q11EdgeS003G001082P07AtanP6 q11EdgeS003G001082P07AtanP5_exact hBridge19
def q11EdgeS003G001082P07AtanSeries : QI := ⟨((-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101 : Rat) / (45045 * 2 ^ 507)), ((-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G001082P07AtanShifted : QI := ⟨((300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G001082P07AtanPositive : QI := ⟨((2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G001082P07AtanValue : QI := ⟨((1543578335933 : Rat) / 1099511627776), ((1543578335935 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7c421a5082305e07 : q11EdgeS003G001082P07AtanSeries.lo = N3.frac (-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5daf5893fb4e1d37 : q11EdgeS003G001082P07AtanSeries.hi = N3.frac (-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanSeries_exact : atser q11EdgeS003G001082P07AtanRatio = q11EdgeS003G001082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P07AtanRatio q11EdgeS003G001082P07AtanDown q11EdgeS003G001082P07AtanUp q11EdgeS003G001082P07AtanH0 q11EdgeS003G001082P07AtanP6 q11EdgeS003G001082P07AtanSeries
    q11EdgeS003G001082P07AtanDown_exact q11EdgeS003G001082P07AtanUp_exact q11EdgeS003G001082P07AtanH0_exact q11EdgeS003G001082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P07AtanDown = N3.frac (-43000571069) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082P07AtanUp = N3.frac (-86001142137) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P07AtanH0 = N3.frac (8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c92fee1eea978580
  have hBridge7 : q11EdgeS003G001082P07AtanP6 = N3.frac (39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ca0e0dec2e3f264c
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-43000571069 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43000571068 rfl
  have hBridge11 : q11EdgeS003G001082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-43000571069 : Int) * (8720034784442681586402939371629295134139467612111861038298687219792485042800828465143249374948505485960020574797130532237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-374966475472579625113057258520243707737940065212439805755214830644088776515076531227470484013063038364360246419266241708726914051353 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanH0) = N3.frac (-374966475472579625113057258520243707737940065212439805755214830644088776515076531227470484013063038364360246419266241708726914051353) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G001082P07AtanDown) = N3.frac (43000571069) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43000571069) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43000571069 : Int) * (39965999552604777460523539619047178052379055661235707350991412046223789327198283753551980970091296562343148696649915675612600561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1718560804105403937260171807336275365905222587488072822306791941302308766042673495199440038890146361247391954695529421222036780535189769709 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G001082P07AtanDown) * q11EdgeS003G001082P07AtanP6) = N3.frac (1718560804105403937260171807336275365905222587488072822306791941302308766042673495199440038890146361247391954695529421222036780535189769709) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1718560804105403937260171807336275365905222587488072822306791941302308766042673495199440038890146361247391954695529421222036780535189769709 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1718560804105403937260171807336275365905222587488072822306791941302308766042673495199440038890146361247391954695529421222036780535189769709 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G001082P07AtanDown) * q11EdgeS003G001082P07AtanP6) / (13 : Rat)) = N3.frac (1718560804105403937260171807336275365905222587488072822306791941302308766042673495199440038890146361247391954695529421222036780535189769709) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-374966475472579625113057258520243707737940065212439805755214830644088776515076531227470484013063038364360246419266241708726914051353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1718560804105403937260171807336275365905222587488072822306791941302308766042673495199440038890146361247391954695529421222036780535189769709 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanH0) - (((-q11EdgeS003G001082P07AtanDown) * q11EdgeS003G001082P07AtanP6) / (13 : Rat))) = N3.frac (-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-374966475472579625113057258520243707737940065212439805755214830644088776515076531227470484013063038364360246419266241708726914051353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1718560804105403937260171807336275365905222587488072822306791941302308766042673495199440038890146361247391954695529421222036780535189769709 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1473246624488259524944624246140743932468147098227901468896782983903463599267855659971553759266916956285231642655815392150471292954793219947178777563486290731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanH0) + (((-q11EdgeS003G001082P07AtanDown) * q11EdgeS003G001082P07AtanP6) / (13 : Rat))) = N3.frac (-1473246624488259524944624246140743932468147098227901468896782983903463599267855659971553759266916956285231642655815392150471292954793219947178777563486290731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-86001142137 : Int) * 549755813888 - (-43000571069 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G001082P07AtanUp - q11EdgeS003G001082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1473246624488259524944624246140743932468147098227901468896782983903463599267855659971553759266916956285231642655815392150471292954793219947178777563486290731 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanH0) + (((-q11EdgeS003G001082P07AtanDown) * q11EdgeS003G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P07AtanUp - q11EdgeS003G001082P07AtanDown)) = N3.frac (-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G001082P07AtanSeries.lo = N3.frac (-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c421a5082305e07
  have hBridge53 : q11EdgeS003G001082P07AtanSeries.hi = N3.frac (-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5daf5893fb4e1d37
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanH0) - (((-q11EdgeS003G001082P07AtanDown) * q11EdgeS003G001082P07AtanP6) / (13 : Rat))) = q11EdgeS003G001082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G001082P07AtanDown * q11EdgeS003G001082P07AtanH0) + (((-q11EdgeS003G001082P07AtanDown) * q11EdgeS003G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P07AtanUp - q11EdgeS003G001082P07AtanDown)) = q11EdgeS003G001082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8e7b145eb2734ead : q11EdgeS003G001082P07AtanShifted.lo = N3.frac (300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6433bccfaabace3d : q11EdgeS003G001082P07AtanShifted.hi = N3.frac (300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanShifted_exact : atanS q11EdgeS003G001082P07AtanReduced = q11EdgeS003G001082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P07AtanReduced q11EdgeS003G001082P07AtanRatio q11EdgeS003G001082P07AtanIndex q11EdgeS003G001082P07AtanSeries q11EdgeS003G001082P07AtanShifted
    q11EdgeS003G001082P07AtanIndex_exact q11EdgeS003G001082P07AtanRatio_exact q11EdgeS003G001082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G001082P07AtanSeries.lo = N3.frac (-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c421a5082305e07
  have hBridge9 : q11EdgeS003G001082P07AtanSeries.hi = N3.frac (-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5daf5893fb4e1d37
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1473246624488271434570996696590029145458771938616187192089314276248122185336008884971302434994238688404701151370098836576717332973682288662067886428590374101 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G001082P07AtanSeries.lo) = N3.frac (300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1473246624471094099718918207314744903266971173393618558333264474932461313471185143617166998725129945980971999608831211960973763495769116667824097288630108971 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G001082P07AtanSeries.hi) = N3.frac (300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G001082P07AtanShifted.lo = N3.frac (300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e7b145eb2734ead
  have hBridge21 : q11EdgeS003G001082P07AtanShifted.hi = N3.frac (300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6433bccfaabace3d
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G001082P07AtanSeries.lo) = q11EdgeS003G001082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G001082P07AtanSeries.hi) = q11EdgeS003G001082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G001082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_997cb11b3024bf53 : q11EdgeS003G001082P07AtanPositive.lo = N3.frac (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc4f529cbe5181a8 : q11EdgeS003G001082P07AtanPositive.hi = N3.frac (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P07AtanPositive_exact : atanP q11EdgeS003G001082P07AtanMagnitude = q11EdgeS003G001082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P07AtanMagnitude q11EdgeS003G001082P07AtanReduced q11EdgeS003G001082P07AtanShifted q11EdgeS003G001082P07AtanPositive
    q11EdgeS003G001082P07AtanReduced_exact q11EdgeS003G001082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P07AtanMagnitude = N3.frac (793913382118616212067) (133764672231250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133764672231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133764672231249999999 rfl
  have hInt7 : (1 : Int) * 133764672231250000000 < (793913382118616212067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660148709887366212066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P07AtanShifted.lo = N3.frac (300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e7b145eb2734ead
  have hBridge24 : q11EdgeS003G001082P07AtanShifted.hi = N3.frac (300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6433bccfaabace3d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (300443545049372279028541317875190917105954324608896709775425196824441881150496846746250781212232394575484402561401118861789799664074352521537785046460192778494501705380549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P07AtanShifted.hi) = N3.frac (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (300443545047734120717667746618739237867759357102933381420416208119527082953127642660789797452826764926621880579558540458125004523458525580592350655613532788402956697439547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P07AtanShifted.lo) = N3.frac (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P07AtanPositive.lo = N3.frac (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_997cb11b3024bf53
  have hBridge46 : q11EdgeS003G001082P07AtanPositive.hi = N3.frac (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc4f529cbe5181a8
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P07AtanShifted.hi) = q11EdgeS003G001082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P07AtanShifted.lo) = q11EdgeS003G001082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P07AtanValue_exact : atanI q11EdgeS003G001082P07AtanArgument = q11EdgeS003G001082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P07AtanArgument q11EdgeS003G001082P07AtanMagnitude q11EdgeS003G001082P07AtanPositive q11EdgeS003G001082P07AtanValue
    q11EdgeS003G001082P07AtanMagnitude_exact q11EdgeS003G001082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P07AtanArgument = N3.frac (793913382118616212067) (133764672231250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133764672231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133764672231249999999 rfl
  have hInt7 : (0 : Int) * 133764672231250000000 ≤ (793913382118616212067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793913382118616212067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P07AtanPositive.lo = N3.frac (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_997cb11b3024bf53
  have hBridge10 : q11EdgeS003G001082P07AtanPositive.hi = N3.frac (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc4f529cbe5181a8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1543578335933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1558378525953832121284928096912120851580988235087442621039476104296583169091582913429270180837501665981857944444216119558635432662918098307725697444394151962030907857043456 rfl
  have hInt13 : (2526872492360356350118549579081034480468439329435527918872985731724461580053690366706948187012851510635291577174664932701958883863724975531087187118898076770270747285359931 : Int) * 1099511627776 < ((1543578335933 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 241546766193161415516147707453103804322315487617755785238293178856375166590162268757215430842434280781590428194040025443930379362343224081033867072981848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P07AtanPositive.lo) = N3.frac (1543578335933) 1099511627776 := root129_rdn_cert (1543578335933 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1543578335935 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1559627354645415496422029741186779638038734098061808607852740867841144346877002766161885714408146938749771521930816478572288479553915085776499812502581542237953751030693887 rfl
  have hInt17 : (2526872492361994508438422776798221127390639675963317370507511239042902370282448417208173962450665866195086527214907190839440920867532083197045450569871043372306090115887813 : Int) * 1099511627776 ≤ (1543578335935 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 240297937501578040379046063178445017864569624643389798425028415311813988804742416024599897271789008013676850707439666430277332471346236612259752014794457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G001082P07AtanPositive.hi) = N3.frac (1543578335935) 1099511627776 := root129_rup_cert (1543578335935 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P07AtanValue.lo = N3.frac (1543578335933) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G001082P07AtanValue.hi = N3.frac (1543578335935) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1543578335933 : Int) * 1099511627776 = (1543578335933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P07AtanPositive.lo) = q11EdgeS003G001082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1543578335935 : Int) * 1099511627776 = (1543578335935 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P07AtanPositive.hi) = q11EdgeS003G001082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P07 : EV := ⟨⟨((-718513024811 : Rat) / 1099511627776), ((-718513024807 : Rat) / 1099511627776)⟩, ⟨((134427493585 : Rat) / 549755813888), ((537709974343 : Rat) / 2199023255552)⟩, ⟨((1543578335933 : Rat) / 1099511627776), ((1543578335935 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G001082P07AtU_exact : edge q11EdgeS003G001082P07U q11EdgeS003G001082Y = q11EdgeS003G001082P07 := by
  refine q11Edge082_exact q11EdgeS003G001082P07U q11EdgeS003G001082Y q11EdgeS003G001082P07LogArgument q11EdgeS003G001082P07AtanArgument q11EdgeS003G001082P07LogValue q11EdgeS003G001082P07AtanValue q11EdgeS003G001082P07
    q11EdgeS003G001082P07LogArgument_exact q11EdgeS003G001082P07AtanArgument_exact q11EdgeS003G001082P07LogValue_exact q11EdgeS003G001082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P07U = N3.frac (793913382118616212067) (630459236105225680625) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (630459236105225680625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630459236105225680624 rfl
  have hInt18 : (0 : Int) * 630459236105225680625 ≤ (793913382118616212067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793913382118616212067 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P07LogValue.lo = N3.frac (134427493585) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G001082P07LogValue.hi = N3.frac (537709974343) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (134427493585 : Int) * (549755813888 : Int) = (134427493585 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.lo) = N3.frac (134427493585) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (537709974343 : Int) * (2199023255552 : Int) = (537709974343 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.hi) = N3.frac (537709974343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P07AtanValue.lo = N3.frac (1543578335933) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G001082P07AtanValue.hi = N3.frac (1543578335935) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((134427493585 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-415328320303 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.lo) - (1 : Rat)) = N3.frac (-415328320303) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630459236105225680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346598630468235099261915627520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (793913382118616212067 : Int) * (-415328320303 : Int) * (346598630468235099261915627520000 : Int) = (-329734711461398666864491549696301 : Int) * 630459236105225680625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.lo) - (1 : Rat))) = N3.frac (-329734711461398666864491549696301) (346598630468235099261915627520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (1543578335933 : Int) * (8664965761705877481547890688 : Int) = (2580953127116700614506328125 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P07AtanValue.lo) = N3.frac (2580953127116700614506328125) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346598630468235099261915627520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346598630468235099261915627520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-329734711461398666864491549696301 : Int) * 8664965761705877481547890688 + (2580953127116700614506328125 : Int) * 346598630468235099261915627520000) * (346598630468235099261915627520000 : Int) = (-226496586376730642284238424696301 : Int) * 346598630468235099261915627520000 * 8664965761705877481547890688 := rfl
  have hBridge57 : ((q11EdgeS003G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P07AtanValue.lo)) = N3.frac (-226496586376730642284238424696301) (346598630468235099261915627520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((537709974343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661313281209 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1661313281209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630459236105225680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (793913382118616212067 : Int) * (-1661313281209 : Int) * (1386394521872940397047662510080000 : Int) = (-1318938845843212927311610350149003 : Int) * 630459236105225680625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1318938845843212927311610350149003) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (1543578335935 : Int) * (8664965761705877481547890688 : Int) = (2580953127120044731312109375 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P07AtanValue.hi) = N3.frac (2580953127120044731312109375) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1318938845843212927311610350149003 : Int) * 8664965761705877481547890688 + (2580953127120044731312109375 : Int) * 1386394521872940397047662510080000) * (1386394521872940397047662510080000 : Int) = (-905986345504005770301672850149003 : Int) * 1386394521872940397047662510080000 * 8664965761705877481547890688 := rfl
  have hBridge77 : ((q11EdgeS003G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P07AtanValue.hi)) = N3.frac (-905986345504005770301672850149003) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346598630468235099261915627520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-718513024811 : Int) * 346598630468235099261915627520000 ≤ (-226496586376730642284238424696301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295131956316865857350483442663424 rfl
  have hInt80 : (-226496586376730642284238424696301 : Int) * 1099511627776 < ((-718513024811 : Int)+1) * 346598630468235099261915627520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51466674151369241911432184856575 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P07AtanValue.lo))) = N3.frac (-718513024811) 1099511627776 := root129_rdn_cert (-718513024811 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386394521872940397047662510080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-718513024807 : Int)-1) * 1386394521872940397047662510080000 < (-905986345504005770301672850149003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228398494923429020366977391132671 rfl
  have hInt84 : (-905986345504005770301672850149003 : Int) * 1099511627776 ≤ (-718513024807 : Int) * 1386394521872940397047662510080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1157996026949511376680685118947328 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P07AtanValue.hi))) = N3.frac (-718513024807) 1099511627776 := root129_rup_cert (-718513024807 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P07.g.lo = N3.frac (-718513024811) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-718513024811 : Int) * 1099511627776 = (-718513024811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P07AtanValue.lo))) = q11EdgeS003G001082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P07.g.hi = N3.frac (-718513024807) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-718513024807 : Int) * 1099511627776 = (-718513024807 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P07AtanValue.hi))) = q11EdgeS003G001082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P07.l.lo = N3.frac (134427493585) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (134427493585 : Int) * 549755813888 = (134427493585 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.lo) = q11EdgeS003G001082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P07.l.hi = N3.frac (537709974343) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (537709974343 : Int) * 2199023255552 = (537709974343 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P07LogValue.hi) = q11EdgeS003G001082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P07.a.lo = N3.frac (1543578335933) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1543578335933 : Int) * 1099511627776 = (1543578335933 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G001082P07AtanValue.lo = q11EdgeS003G001082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P07.a.hi = N3.frac (1543578335935) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1543578335935 : Int) * 1099511627776 = (1543578335935 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G001082P07AtanValue.hi = q11EdgeS003G001082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P07_exact : edge (q11EdgeS003G001082X - pinnedEdge 7) q11EdgeS003G001082Y = q11EdgeS003G001082P07 := by
  rw [q11EdgeS003G001082P07U_exact]
  exact q11EdgeS003G001082P07AtU_exact

end Li2Lean.P0.Q11Data
end
