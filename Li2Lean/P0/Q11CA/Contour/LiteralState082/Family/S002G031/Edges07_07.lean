/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082P07U : Rat := ((1272028070625688843 : Rat) / 1007349379998675625)
def q11EdgeS002G031082P07LogArgument : Rat := ((1656596296110767288217632548254678649 : Rat) / 1014752773383716183329726753969140625)
def q11EdgeS002G031082P07AtanArgument : Rat := ((1272028070625688843 : Rat) / 196318322250000000)
theorem q11EdgeS002G031082P07U_exact : q11EdgeS002G031082X - pinnedEdge 7 = q11EdgeS002G031082P07U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1007349379998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (36 : Int) * 8058795039989405000) * (1007349379998675625 : Int) = (1272028070625688843 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 7) = N3.frac (1272028070625688843) (1007349379998675625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P07U = N3.frac (1272028070625688843) (1007349379998675625) := rfl
  have hInt9 : (1007349379998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1007349379998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1272028070625688843 : Int) * 1007349379998675625 = (1272028070625688843 : Int) * 1007349379998675625 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 7) = q11EdgeS002G031082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P07LogArgument_exact : q11EdgeS002G031082P07U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P07LogArgument := by
  have hBridge1 : q11EdgeS002G031082P07U = N3.frac (1272028070625688843) (1007349379998675625) := rfl
  have hInt2 : (1007349379998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1007349379998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014752773383716183329726753969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272028070625688843 : Int) * (1272028070625688843 : Int) * (1014752773383716183329726753969140625 : Int) = (1618055412459712443155132548254678649 : Int) * 1007349379998675625 * 1007349379998675625 := rfl
  have hBridge6 : (q11EdgeS002G031082P07U * q11EdgeS002G031082P07U) = N3.frac (1618055412459712443155132548254678649) (1014752773383716183329726753969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07U ^ 2) = (q11EdgeS002G031082P07U * q11EdgeS002G031082P07U) := pow_two q11EdgeS002G031082P07U
  have hBridge8 : (q11EdgeS002G031082P07U ^ 2) = N3.frac (1618055412459712443155132548254678649) (1014752773383716183329726753969140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (1014752773383716183329726753969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1014752773383716183329726753969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1618055412459712443155132548254678649 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 1014752773383716183329726753969140625) * (1014752773383716183329726753969140625 : Int) = (1656596296110767288217632548254678649 : Int) * 1014752773383716183329726753969140625 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P07U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (1656596296110767288217632548254678649) (1014752773383716183329726753969140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P07LogArgument = N3.frac (1656596296110767288217632548254678649) (1014752773383716183329726753969140625) := rfl
  have hInt23 : (1014752773383716183329726753969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1014752773383716183329726753969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1656596296110767288217632548254678649 : Int) * 1014752773383716183329726753969140625 = (1656596296110767288217632548254678649 : Int) * 1014752773383716183329726753969140625 := rfl
  have hBridge26 : ((q11EdgeS002G031082P07U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P07AtanArgument_exact : q11EdgeS002G031082P07U / q11EdgeS002G031082Y = q11EdgeS002G031082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P07U = N3.frac (1272028070625688843) (1007349379998675625) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (1007349379998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (196318322250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1272028070625688843 : Int) * 1611759007997881 * (196318322250000000 : Int) = (1272028070625688843 : Int) * 1007349379998675625 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P07U / q11EdgeS002G031082Y) = N3.frac (1272028070625688843) (196318322250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P07AtanArgument = N3.frac (1272028070625688843) (196318322250000000) := rfl
  have hInt10 : (196318322250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (196318322250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272028070625688843 : Int) * 196318322250000000 = (1272028070625688843 : Int) * 196318322250000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P07U / q11EdgeS002G031082Y) = q11EdgeS002G031082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P07LogK : Int := 1
def q11EdgeS002G031082P07LogDown : Rat := ((897483080549 : Rat) / 1099511627776)
def q11EdgeS002G031082P07LogUp : Rat := ((448741540275 : Rat) / 549755813888)
def q11EdgeS002G031082P07LogY : Rat := ((-202028547227 : Rat) / 1996994708325)
theorem q11EdgeS002G031082P07LogK_exact : logRed q11EdgeS002G031082P07LogArgument = q11EdgeS002G031082P07LogK := by
  have hBridge1 : q11EdgeS002G031082P07LogArgument = N3.frac (1656596296110767288217632548254678649) (1014752773383716183329726753969140625) := rfl
  have hInt2 : (1014752773383716183329726753969140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-260403151280341669161067497347626151 : Int) * 1656596296110767288217632548254678649 + (425111324867957490754011484452974064 : Int) * 1014752773383716183329726753969140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P07LogArgument.num = (1656596296110767288217632548254678649 : Int) ∧ q11EdgeS002G031082P07LogArgument.den = (1014752773383716183329726753969140625 : Nat) := N3.canonical hInt2 (-260403151280341669161067497347626151) (425111324867957490754011484452974064) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1656596296110767288217632548254678649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1656596296110767288217632548254678649 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1656596296110767288217632548254678649 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1014752773383716183329726753969140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1014752773383716183329726753969140625 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1014752773383716183329726753969140625 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1014752773383716183329726753969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2029505546767432366659453507938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1656596296110767288217632548254678649 : Int) * 1 * (2029505546767432366659453507938281250 : Int) = (1656596296110767288217632548254678649 : Int) * 1014752773383716183329726753969140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P07LogArgument / pow2z (1 : Int)) = N3.frac (1656596296110767288217632548254678649) (2029505546767432366659453507938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2029505546767432366659453507938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2029505546767432366659453507938281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1656596296110767288217632548254678649 : Int) * 3 ≤ (4 : Int) * 2029505546767432366659453507938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3148233298737427601984916386989089053 rfl
  have hBridge42 : (q11EdgeS002G031082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2029505546767432366659453507938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2029505546767432366659453507938281249 rfl
  have hInt45 : (2 : Int) * 2029505546767432366659453507938281250 ≤ (1656596296110767288217632548254678649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910777794797437131333990628887473447 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1656596296110767288217632548254678649 : Int) - (Nat.log2 1014752773383716183329726753969140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G031082P07LogDown_exact : rdn (q11EdgeS002G031082P07LogArgument / pow2z q11EdgeS002G031082P07LogK) = q11EdgeS002G031082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogArgument = N3.frac (1656596296110767288217632548254678649) (1014752773383716183329726753969140625) := rfl
  have hInt10 : (1014752773383716183329726753969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2029505546767432366659453507938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1656596296110767288217632548254678649 : Int) * 1 * (2029505546767432366659453507938281250 : Int) = (1656596296110767288217632548254678649 : Int) * 1014752773383716183329726753969140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P07LogArgument / pow2z q11EdgeS002G031082P07LogK) = N3.frac (1656596296110767288217632548254678649) (2029505546767432366659453507938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2029505546767432366659453507938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897483080549 : Int) * 2029505546767432366659453507938281250 ≤ (1656596296110767288217632548254678649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324449771966494159247507155416148374 rfl
  have hInt18 : (1656596296110767288217632548254678649 : Int) * 1099511627776 < ((897483080549 : Int)+1) * 2029505546767432366659453507938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1705055774800938207411946352522132875 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P07LogArgument / pow2z q11EdgeS002G031082P07LogK)) = N3.frac (897483080549) 1099511627776 := root129_rdn_cert (897483080549 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P07LogDown = N3.frac (897483080549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897483080549 : Int) * 1099511627776 = (897483080549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P07LogArgument / pow2z q11EdgeS002G031082P07LogK)) = q11EdgeS002G031082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P07LogUp_exact : rup (q11EdgeS002G031082P07LogArgument / pow2z q11EdgeS002G031082P07LogK) = q11EdgeS002G031082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogArgument = N3.frac (1656596296110767288217632548254678649) (1014752773383716183329726753969140625) := rfl
  have hInt10 : (1014752773383716183329726753969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2029505546767432366659453507938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1656596296110767288217632548254678649 : Int) * 1 * (2029505546767432366659453507938281250 : Int) = (1656596296110767288217632548254678649 : Int) * 1014752773383716183329726753969140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P07LogArgument / pow2z q11EdgeS002G031082P07LogK) = N3.frac (1656596296110767288217632548254678649) (2029505546767432366659453507938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2029505546767432366659453507938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897483080550 : Int)-1) * 2029505546767432366659453507938281250 < (1656596296110767288217632548254678649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324449771966494159247507155416148373 rfl
  have hInt18 : (1656596296110767288217632548254678649 : Int) * 1099511627776 ≤ (897483080550 : Int) * 2029505546767432366659453507938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1705055774800938207411946352522132876 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P07LogArgument / pow2z q11EdgeS002G031082P07LogK)) = N3.frac (897483080550) 1099511627776 := root129_rup_cert (897483080550 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P07LogUp = N3.frac (448741540275) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897483080550 : Int) * 549755813888 = (448741540275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P07LogArgument / pow2z q11EdgeS002G031082P07LogK)) = q11EdgeS002G031082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P07LogY_exact : logCoordinate q11EdgeS002G031082P07LogDown = q11EdgeS002G031082P07LogY := by
  have hBridge1 : q11EdgeS002G031082P07LogDown = N3.frac (897483080549) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((897483080549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-202028547227 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P07LogDown - (1 : Rat)) = N3.frac (-202028547227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((897483080549 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1996994708325 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P07LogDown + (1 : Rat)) = N3.frac (1996994708325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-202028547227 : Int) * 1099511627776 * (1996994708325 : Int) = (-202028547227 : Int) * 1099511627776 * (1996994708325 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P07LogDown - (1 : Rat)) / (q11EdgeS002G031082P07LogDown + (1 : Rat))) = N3.frac (-202028547227) (1996994708325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P07LogDown = ((q11EdgeS002G031082P07LogDown - (1 : Rat)) / (q11EdgeS002G031082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P07LogDown = N3.frac (-202028547227) (1996994708325) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt23 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-202028547227 : Int) * 1996994708325 = (-202028547227 : Int) * 1996994708325 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P07LogDown = q11EdgeS002G031082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P07LogH0 : Rat := ((77937790774417058652120169546682989741299196676347369738479219833713450520074814704331631973022516196017753337307314497108668 : Rat) / 77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125)
def q11EdgeS002G031082P07LogH1 : Rat := ((6532253996909666401605340341574038854779183811508151784465487080760308414189750931599476038265689967 : Rat) / 19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125)
def q11EdgeS002G031082P07LogH2 : Rat := ((983945038005619825601483451474071842164007182017577975001488565150445690848 : Rat) / 4883736341108509139106314204804118509464083100710849849839621206399658203125)
def q11EdgeS002G031082P07LogH3 : Rat := ((176348784325496259333651590179748921191378767122887 : Rat) / 1224611635324754421463948551611418833820532311328125)
def q11EdgeS002G031082P07LogH4 : Rat := ((4915022924545604399096404 : Rat) / 43867866515858570067361875)
def q11EdgeS002G031082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P07LogP1 : Rat := ((40815533894652169389529 : Rat) / 3987987865078051824305625)
def q11EdgeS002G031082P07LogP2 : Rat := ((1665907807105500086882325701304490628534841841 : Rat) / 15904047212009797681349981189758686153513406640625)
def q11EdgeS002G031082P07LogP3 : Rat := ((67994916566280206907537098531301060076848697173422728165151536482889 : Rat) / 63425147287123495313069015646806733889143936372868179868047028654541015625)
def q11EdgeS002G031082P07LogP4 : Rat := ((2775248821775056085764019620571980315982826779040006326076381055434454122379588090884269281 : Rat) / 252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625)
def q11EdgeS002G031082P07LogP5 : Rat := ((113273262351253299242140428558749139197199502934315351646079221299289986674120370310111298692120982680779017758649 : Rat) / 1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625)
def q11EdgeS002G031082P07LogP6 : Rat := ((4623308678855406522954482298282104942791070125317592535770169836218893620253497951838582629648830541440008899049301405043016368189786321 : Rat) / 4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625)
theorem q11EdgeS002G031082P07LogH6_exact : hsum (q11EdgeS002G031082P07LogY ^ 2) 6 0 = q11EdgeS002G031082P07LogH6 := by
  have hBridge1 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt2 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge6 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge8 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P07LogH5_exact : hsum (q11EdgeS002G031082P07LogY ^ 2) 5 1 = q11EdgeS002G031082P07LogH5 := by
  have hBridge1 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt2 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge6 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge8 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40815533894652169389529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3987987865078051824305625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH6)) = q11EdgeS002G031082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 5 0 q11EdgeS002G031082P07LogH6 q11EdgeS002G031082P07LogH5 q11EdgeS002G031082P07LogH6_exact hBridge32
theorem q11EdgeS002G031082P07LogH4_exact : hsum (q11EdgeS002G031082P07LogY ^ 2) 4 2 = q11EdgeS002G031082P07LogH4 := by
  have hBridge1 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt2 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge6 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge8 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogH4 = N3.frac (4915022924545604399096404) (43867866515858570067361875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43867866515858570067361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40815533894652169389529 : Int) * (1 : Int) * (43867866515858570067361875 : Int) = (40815533894652169389529 : Int) * 3987987865078051824305625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH5) = N3.frac (40815533894652169389529) (43867866515858570067361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43867866515858570067361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43867866515858570067361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43867866515858570067361875 + (40815533894652169389529 : Int) * 9) * (43867866515858570067361875 : Int) = (4915022924545604399096404 : Int) * 9 * 43867866515858570067361875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH5)) = N3.frac (4915022924545604399096404) (43867866515858570067361875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43867866515858570067361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43867866515858570067361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4915022924545604399096404 : Int) * 43867866515858570067361875 = (4915022924545604399096404 : Int) * 43867866515858570067361875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH5)) = q11EdgeS002G031082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 4 1 q11EdgeS002G031082P07LogH5 q11EdgeS002G031082P07LogH4 q11EdgeS002G031082P07LogH5_exact hBridge32
theorem q11EdgeS002G031082P07LogH3_exact : hsum (q11EdgeS002G031082P07LogY ^ 2) 3 3 = q11EdgeS002G031082P07LogH3 := by
  have hBridge1 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt2 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge6 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge8 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogH3 = N3.frac (176348784325496259333651590179748921191378767122887) (1224611635324754421463948551611418833820532311328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P07LogH4 = N3.frac (4915022924545604399096404) (43867866515858570067361875) := rfl
  have hInt19 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43867866515858570067361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174944519332107774494849793087345547688647473046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40815533894652169389529 : Int) * (4915022924545604399096404 : Int) * (174944519332107774494849793087345547688647473046875 : Int) = (200609284769783548400256727486196214675899153716 : Int) * 3987987865078051824305625 * 43867866515858570067361875 := rfl
  have hBridge23 : ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH4) = N3.frac (200609284769783548400256727486196214675899153716) (174944519332107774494849793087345547688647473046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174944519332107774494849793087345547688647473046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1224611635324754421463948551611418833820532311328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174944519332107774494849793087345547688647473046875 + (200609284769783548400256727486196214675899153716 : Int) * 7) * (1224611635324754421463948551611418833820532311328125 : Int) = (176348784325496259333651590179748921191378767122887 : Int) * 7 * 174944519332107774494849793087345547688647473046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH4)) = N3.frac (176348784325496259333651590179748921191378767122887) (1224611635324754421463948551611418833820532311328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1224611635324754421463948551611418833820532311328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1224611635324754421463948551611418833820532311328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176348784325496259333651590179748921191378767122887 : Int) * 1224611635324754421463948551611418833820532311328125 = (176348784325496259333651590179748921191378767122887 : Int) * 1224611635324754421463948551611418833820532311328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH4)) = q11EdgeS002G031082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 3 2 q11EdgeS002G031082P07LogH4 q11EdgeS002G031082P07LogH3 q11EdgeS002G031082P07LogH4_exact hBridge32
theorem q11EdgeS002G031082P07LogH2_exact : hsum (q11EdgeS002G031082P07LogY ^ 2) 2 4 = q11EdgeS002G031082P07LogH2 := by
  have hBridge1 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt2 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge6 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge8 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogH2 = N3.frac (983945038005619825601483451474071842164007182017577975001488565150445690848) (4883736341108509139106314204804118509464083100710849849839621206399658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P07LogH3 = N3.frac (176348784325496259333651590179748921191378767122887) (1224611635324754421463948551611418833820532311328125) := rfl
  have hInt19 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1224611635324754421463948551611418833820532311328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4883736341108509139106314204804118509464083100710849849839621206399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40815533894652169389529 : Int) * (176348784325496259333651590179748921191378767122887 : Int) * (4883736341108509139106314204804118509464083100710849849839621206399658203125 : Int) = (7197769783917997780220610513248140271190561875408005033564323870514050223 : Int) * 3987987865078051824305625 * 1224611635324754421463948551611418833820532311328125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH3) = N3.frac (7197769783917997780220610513248140271190561875408005033564323870514050223) (4883736341108509139106314204804118509464083100710849849839621206399658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4883736341108509139106314204804118509464083100710849849839621206399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4883736341108509139106314204804118509464083100710849849839621206399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4883736341108509139106314204804118509464083100710849849839621206399658203125 + (7197769783917997780220610513248140271190561875408005033564323870514050223 : Int) * 5) * (4883736341108509139106314204804118509464083100710849849839621206399658203125 : Int) = (983945038005619825601483451474071842164007182017577975001488565150445690848 : Int) * 5 * 4883736341108509139106314204804118509464083100710849849839621206399658203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH3)) = N3.frac (983945038005619825601483451474071842164007182017577975001488565150445690848) (4883736341108509139106314204804118509464083100710849849839621206399658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4883736341108509139106314204804118509464083100710849849839621206399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4883736341108509139106314204804118509464083100710849849839621206399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (983945038005619825601483451474071842164007182017577975001488565150445690848 : Int) * 4883736341108509139106314204804118509464083100710849849839621206399658203125 = (983945038005619825601483451474071842164007182017577975001488565150445690848 : Int) * 4883736341108509139106314204804118509464083100710849849839621206399658203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH3)) = q11EdgeS002G031082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 2 3 q11EdgeS002G031082P07LogH3 q11EdgeS002G031082P07LogH2 q11EdgeS002G031082P07LogH3_exact hBridge32
theorem q11EdgeS002G031082P07LogH1_exact : hsum (q11EdgeS002G031082P07LogY ^ 2) 1 5 = q11EdgeS002G031082P07LogH1 := by
  have hBridge1 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt2 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge6 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge8 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogH1 = N3.frac (6532253996909666401605340341574038854779183811508151784465487080760308414189750931599476038265689967) (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P07LogH2 = N3.frac (983945038005619825601483451474071842164007182017577975001488565150445690848) (4883736341108509139106314204804118509464083100710849849839621206399658203125) := rfl
  have hInt19 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4883736341108509139106314204804118509464083100710849849839621206399658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40815533894652169389529 : Int) * (983945038005619825601483451474071842164007182017577975001488565150445690848 : Int) * (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 : Int) = (40160242049193192989081930535653862443820694772973870148653916645855320124413229912354608822330592 : Int) * 3987987865078051824305625 * 4883736341108509139106314204804118509464083100710849849839621206399658203125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH2) = N3.frac (40160242049193192989081930535653862443820694772973870148653916645855320124413229912354608822330592) (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 + (40160242049193192989081930535653862443820694772973870148653916645855320124413229912354608822330592 : Int) * 3) * (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 : Int) = (6532253996909666401605340341574038854779183811508151784465487080760308414189750931599476038265689967 : Int) * 3 * 19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH2)) = N3.frac (6532253996909666401605340341574038854779183811508151784465487080760308414189750931599476038265689967) (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6532253996909666401605340341574038854779183811508151784465487080760308414189750931599476038265689967 : Int) * 19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 = (6532253996909666401605340341574038854779183811508151784465487080760308414189750931599476038265689967 : Int) * 19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH2)) = q11EdgeS002G031082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 1 4 q11EdgeS002G031082P07LogH2 q11EdgeS002G031082P07LogH1 q11EdgeS002G031082P07LogH2_exact hBridge32
theorem q11EdgeS002G031082P07LogH0_exact : hsum (q11EdgeS002G031082P07LogY ^ 2) 0 6 = q11EdgeS002G031082P07LogH0 := by
  have hBridge1 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt2 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge6 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge8 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P07LogH0 = N3.frac (77937790774417058652120169546682989741299196676347369738479219833713450520074814704331631973022516196017753337307314497108668) (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P07LogH1 = N3.frac (6532253996909666401605340341574038854779183811508151784465487080760308414189750931599476038265689967) (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125) := rfl
  have hInt19 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40815533894652169389529 : Int) * (6532253996909666401605340341574038854779183811508151784465487080760308414189750931599476038265689967 : Int) * (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 : Int) = (266617434419343596372368732112614717143863338003143343006595821372073412064284256355772381818703899148796239967684370155543 : Int) * 3987987865078051824305625 * 19476281264581419625848775233115154977006089350205533742950499492343359282196013105061364288330078125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH1) = N3.frac (266617434419343596372368732112614717143863338003143343006595821372073412064284256355772381818703899148796239967684370155543) (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 + (266617434419343596372368732112614717143863338003143343006595821372073412064284256355772381818703899148796239967684370155543 : Int) * 1) * (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 : Int) = (77937790774417058652120169546682989741299196676347369738479219833713450520074814704331631973022516196017753337307314497108668 : Int) * 1 * 77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH1)) = N3.frac (77937790774417058652120169546682989741299196676347369738479219833713450520074814704331631973022516196017753337307314497108668) (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77937790774417058652120169546682989741299196676347369738479219833713450520074814704331631973022516196017753337307314497108668 : Int) * 77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 = (77937790774417058652120169546682989741299196676347369738479219833713450520074814704331631973022516196017753337307314497108668 : Int) * 77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P07LogY ^ 2) * q11EdgeS002G031082P07LogH1)) = q11EdgeS002G031082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 0 5 q11EdgeS002G031082P07LogH1 q11EdgeS002G031082P07LogH0 q11EdgeS002G031082P07LogH1_exact hBridge32
theorem q11EdgeS002G031082P07LogP0_exact : (q11EdgeS002G031082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P07LogP0 := by
  have hBridge1 : q11EdgeS002G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P07LogP1_exact : (q11EdgeS002G031082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P07LogP1 := by
  have hBridge1 : q11EdgeS002G031082P07LogP1 = N3.frac (40815533894652169389529) (3987987865078051824305625) := rfl
  have hBridge2 : q11EdgeS002G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt4 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge8 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge10 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40815533894652169389529 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1 * 3987987865078051824305625 := rfl
  have hBridge15 : (q11EdgeS002G031082P07LogP0 * (q11EdgeS002G031082P07LogY ^ 2)) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40815533894652169389529 : Int) * 3987987865078051824305625 = (40815533894652169389529 : Int) * 3987987865078051824305625 := rfl
  have hBridge19 : (q11EdgeS002G031082P07LogP0 * (q11EdgeS002G031082P07LogY ^ 2)) = q11EdgeS002G031082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 0 q11EdgeS002G031082P07LogP0 q11EdgeS002G031082P07LogP1 q11EdgeS002G031082P07LogP0_exact hBridge19
theorem q11EdgeS002G031082P07LogP2_exact : (q11EdgeS002G031082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P07LogP2 := by
  have hBridge1 : q11EdgeS002G031082P07LogP2 = N3.frac (1665907807105500086882325701304490628534841841) (15904047212009797681349981189758686153513406640625) := rfl
  have hBridge2 : q11EdgeS002G031082P07LogP1 = N3.frac (40815533894652169389529) (3987987865078051824305625) := rfl
  have hBridge3 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt4 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge8 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge10 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge9.trans hBridge8
  have hInt11 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15904047212009797681349981189758686153513406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40815533894652169389529 : Int) * (40815533894652169389529 : Int) * (15904047212009797681349981189758686153513406640625 : Int) = (1665907807105500086882325701304490628534841841 : Int) * 3987987865078051824305625 * 3987987865078051824305625 := rfl
  have hBridge15 : (q11EdgeS002G031082P07LogP1 * (q11EdgeS002G031082P07LogY ^ 2)) = N3.frac (1665907807105500086882325701304490628534841841) (15904047212009797681349981189758686153513406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15904047212009797681349981189758686153513406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15904047212009797681349981189758686153513406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1665907807105500086882325701304490628534841841 : Int) * 15904047212009797681349981189758686153513406640625 = (1665907807105500086882325701304490628534841841 : Int) * 15904047212009797681349981189758686153513406640625 := rfl
  have hBridge19 : (q11EdgeS002G031082P07LogP1 * (q11EdgeS002G031082P07LogY ^ 2)) = q11EdgeS002G031082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 1 q11EdgeS002G031082P07LogP1 q11EdgeS002G031082P07LogP2 q11EdgeS002G031082P07LogP1_exact hBridge19
theorem q11EdgeS002G031082P07LogP3_exact : (q11EdgeS002G031082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P07LogP3 := by
  have hBridge1 : q11EdgeS002G031082P07LogP3 = N3.frac (67994916566280206907537098531301060076848697173422728165151536482889) (63425147287123495313069015646806733889143936372868179868047028654541015625) := rfl
  have hBridge2 : q11EdgeS002G031082P07LogP2 = N3.frac (1665907807105500086882325701304490628534841841) (15904047212009797681349981189758686153513406640625) := rfl
  have hBridge3 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt4 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge8 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge10 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge9.trans hBridge8
  have hInt11 : (15904047212009797681349981189758686153513406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63425147287123495313069015646806733889143936372868179868047028654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1665907807105500086882325701304490628534841841 : Int) * (40815533894652169389529 : Int) * (63425147287123495313069015646806733889143936372868179868047028654541015625 : Int) = (67994916566280206907537098531301060076848697173422728165151536482889 : Int) * 15904047212009797681349981189758686153513406640625 * 3987987865078051824305625 := rfl
  have hBridge15 : (q11EdgeS002G031082P07LogP2 * (q11EdgeS002G031082P07LogY ^ 2)) = N3.frac (67994916566280206907537098531301060076848697173422728165151536482889) (63425147287123495313069015646806733889143936372868179868047028654541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63425147287123495313069015646806733889143936372868179868047028654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63425147287123495313069015646806733889143936372868179868047028654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67994916566280206907537098531301060076848697173422728165151536482889 : Int) * 63425147287123495313069015646806733889143936372868179868047028654541015625 = (67994916566280206907537098531301060076848697173422728165151536482889 : Int) * 63425147287123495313069015646806733889143936372868179868047028654541015625 := rfl
  have hBridge19 : (q11EdgeS002G031082P07LogP2 * (q11EdgeS002G031082P07LogY ^ 2)) = q11EdgeS002G031082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 2 q11EdgeS002G031082P07LogP2 q11EdgeS002G031082P07LogP3 q11EdgeS002G031082P07LogP2_exact hBridge19
theorem q11EdgeS002G031082P07LogP4_exact : (q11EdgeS002G031082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P07LogP4 := by
  have hBridge1 : q11EdgeS002G031082P07LogP4 = N3.frac (2775248821775056085764019620571980315982826779040006326076381055434454122379588090884269281) (252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625) := rfl
  have hBridge2 : q11EdgeS002G031082P07LogP3 = N3.frac (67994916566280206907537098531301060076848697173422728165151536482889) (63425147287123495313069015646806733889143936372868179868047028654541015625) := rfl
  have hBridge3 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt4 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge8 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge10 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge9.trans hBridge8
  have hInt11 : (63425147287123495313069015646806733889143936372868179868047028654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67994916566280206907537098531301060076848697173422728165151536482889 : Int) * (40815533894652169389529 : Int) * (252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625 : Int) = (2775248821775056085764019620571980315982826779040006326076381055434454122379588090884269281 : Int) * 63425147287123495313069015646806733889143936372868179868047028654541015625 * 3987987865078051824305625 := rfl
  have hBridge15 : (q11EdgeS002G031082P07LogP3 * (q11EdgeS002G031082P07LogY ^ 2)) = N3.frac (2775248821775056085764019620571980315982826779040006326076381055434454122379588090884269281) (252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2775248821775056085764019620571980315982826779040006326076381055434454122379588090884269281 : Int) * 252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625 = (2775248821775056085764019620571980315982826779040006326076381055434454122379588090884269281 : Int) * 252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625 := rfl
  have hBridge19 : (q11EdgeS002G031082P07LogP3 * (q11EdgeS002G031082P07LogY ^ 2)) = q11EdgeS002G031082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 3 q11EdgeS002G031082P07LogP3 q11EdgeS002G031082P07LogP4 q11EdgeS002G031082P07LogP3_exact hBridge19
theorem q11EdgeS002G031082P07LogP5_exact : (q11EdgeS002G031082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P07LogP5 := by
  have hBridge1 : q11EdgeS002G031082P07LogP5 = N3.frac (113273262351253299242140428558749139197199502934315351646079221299289986674120370310111298692120982680779017758649) (1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625) := rfl
  have hBridge2 : q11EdgeS002G031082P07LogP4 = N3.frac (2775248821775056085764019620571980315982826779040006326076381055434454122379588090884269281) (252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625) := rfl
  have hBridge3 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt4 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge8 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge10 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge9.trans hBridge8
  have hInt11 : (252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2775248821775056085764019620571980315982826779040006326076381055434454122379588090884269281 : Int) * (40815533894652169389529 : Int) * (1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625 : Int) = (113273262351253299242140428558749139197199502934315351646079221299289986674120370310111298692120982680779017758649 : Int) * 252938717721836618517516561469027986714364796755916022635720772627835834833714455909887847900390625 * 3987987865078051824305625 := rfl
  have hBridge15 : (q11EdgeS002G031082P07LogP4 * (q11EdgeS002G031082P07LogY ^ 2)) = N3.frac (113273262351253299242140428558749139197199502934315351646079221299289986674120370310111298692120982680779017758649) (1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113273262351253299242140428558749139197199502934315351646079221299289986674120370310111298692120982680779017758649 : Int) * 1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625 = (113273262351253299242140428558749139197199502934315351646079221299289986674120370310111298692120982680779017758649 : Int) * 1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625 := rfl
  have hBridge19 : (q11EdgeS002G031082P07LogP4 * (q11EdgeS002G031082P07LogY ^ 2)) = q11EdgeS002G031082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 4 q11EdgeS002G031082P07LogP4 q11EdgeS002G031082P07LogP5 q11EdgeS002G031082P07LogP4_exact hBridge19
theorem q11EdgeS002G031082P07LogP6_exact : (q11EdgeS002G031082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P07LogP6 := by
  have hBridge1 : q11EdgeS002G031082P07LogP6 = N3.frac (4623308678855406522954482298282104942791070125317592535770169836218893620253497951838582629648830541440008899049301405043016368189786321) (4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625) := rfl
  have hBridge2 : q11EdgeS002G031082P07LogP5 = N3.frac (113273262351253299242140428558749139197199502934315351646079221299289986674120370310111298692120982680779017758649) (1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625) := rfl
  have hBridge3 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hInt4 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge8 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge10 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge9.trans hBridge8
  have hInt11 : (1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113273262351253299242140428558749139197199502934315351646079221299289986674120370310111298692120982680779017758649 : Int) * (40815533894652169389529 : Int) * (4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625 : Int) = (4623308678855406522954482298282104942791070125317592535770169836218893620253497951838582629648830541440008899049301405043016368189786321 : Int) * 1008716536883087208516205205384030844469549783614860083058086026134303598805331564259426747937711848011285157108306884765625 * 3987987865078051824305625 := rfl
  have hBridge15 : (q11EdgeS002G031082P07LogP5 * (q11EdgeS002G031082P07LogY ^ 2)) = N3.frac (4623308678855406522954482298282104942791070125317592535770169836218893620253497951838582629648830541440008899049301405043016368189786321) (4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4623308678855406522954482298282104942791070125317592535770169836218893620253497951838582629648830541440008899049301405043016368189786321 : Int) * 4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625 = (4623308678855406522954482298282104942791070125317592535770169836218893620253497951838582629648830541440008899049301405043016368189786321 : Int) * 4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625 := rfl
  have hBridge19 : (q11EdgeS002G031082P07LogP5 * (q11EdgeS002G031082P07LogY ^ 2)) = q11EdgeS002G031082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07LogY ^ 2) 5 q11EdgeS002G031082P07LogP5 q11EdgeS002G031082P07LogP6 q11EdgeS002G031082P07LogP5_exact hBridge19
def q11EdgeS002G031082P07LogPositive : QI := ⟨((538892708865 : Rat) / 1099511627776), ((134723177217 : Rat) / 274877906944)⟩
theorem q11EdgeS002G031082P07LogPositive_exact : logPos q11EdgeS002G031082P07LogArgument q11EdgeS002G031082P07LogK = q11EdgeS002G031082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P07LogArgument q11EdgeS002G031082P07LogK q11EdgeS002G031082P07LogDown q11EdgeS002G031082P07LogUp q11EdgeS002G031082P07LogY q11EdgeS002G031082P07LogH0 q11EdgeS002G031082P07LogP6 q11EdgeS002G031082P07LogPositive
    q11EdgeS002G031082P07LogDown_exact q11EdgeS002G031082P07LogUp_exact q11EdgeS002G031082P07LogY_exact q11EdgeS002G031082P07LogH0_exact q11EdgeS002G031082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P07LogDown = N3.frac (897483080549) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082P07LogUp = N3.frac (448741540275) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G031082P07LogY = N3.frac (-202028547227) (1996994708325) := rfl
  have hBridge7 : q11EdgeS002G031082P07LogH0 = N3.frac (77937790774417058652120169546682989741299196676347369738479219833713450520074814704331631973022516196017753337307314497108668) (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125) := rfl
  have hBridge8 : q11EdgeS002G031082P07LogP6 = N3.frac (4623308678855406522954482298282104942791070125317592535770169836218893620253497951838582629648830541440008899049301405043016368189786321) (4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (897483080549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897483080548 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1996994708325 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996994708324 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-202028547227 : Int) * 1 < (0 : Int) * 1996994708325 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202028547226 rfl
  have hBridge16 : q11EdgeS002G031082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082P07LogY) = N3.frac (202028547227) (1996994708325) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-202028547227) (1996994708325))
  have hInt18 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-202028547227 : Int) * (77937790774417058652120169546682989741299196676347369738479219833713450520074814704331631973022516196017753337307314497108668 : Int) * (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 : Int) = (-15745658644237361637294288636941291574147621268064606021067579703333492925180062414067337151531762603241545069436627647891660287989063636 : Int) * 1996994708325 * 77671173339997715055747800814570375024155333338344226395472624012341377108010530447975859591203812296868957097339630126953125 := rfl
  have hBridge22 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0) = N3.frac (-15745658644237361637294288636941291574147621268064606021067579703333492925180062414067337151531762603241545069436627647891660287989063636) (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15745658644237361637294288636941291574147621268064606021067579703333492925180062414067337151531762603241545069436627647891660287989063636 : Int) * (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 : Int) = (-31491317288474723274588577273882583148295242536129212042135159406666985850360124828134674303063525206483090138873255295783320575978127272 : Int) * 1 * 155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) = N3.frac (-31491317288474723274588577273882583148295242536129212042135159406666985850360124828134674303063525206483090138873255295783320575978127272) (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8033409081779491335626272679086674508662773128126377276397455766857852251783664381816458927197372513885273517111876473553186064341709237509389221668243408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202028547227 : Int) * (4623308678855406522954482298282104942791070125317592535770169836218893620253497951838582629648830541440008899049301405043016368189786321 : Int) * (8033409081779491335626272679086674508662773128126377276397455766857852251783664381816458927197372513885273517111876473553186064341709237509389221668243408203125 : Int) = (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867 : Int) * 1996994708325 * 4022749308393308877210328237881999350471550342848040944819490457954442337434812382161878469532109551933443537564701109786144813189566135406494140625 := rfl
  have hBridge32 : ((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) = N3.frac (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867) (8033409081779491335626272679086674508662773128126377276397455766857852251783664381816458927197372513885273517111876473553186064341709237509389221668243408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1996994708325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-202028547227 : Int) * (-202028547227 : Int) * (3987987865078051824305625 : Int) = (40815533894652169389529 : Int) * 1996994708325 * 1996994708325 := rfl
  have hBridge37 : (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) = N3.frac (40815533894652169389529) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082P07LogY ^ 2) = (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogY) := pow_two q11EdgeS002G031082P07LogY
  have hBridge39 : (q11EdgeS002G031082P07LogY ^ 2) = N3.frac (40815533894652169389529) (3987987865078051824305625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3987987865078051824305625 - (40815533894652169389529 : Int) * 1) * (3987987865078051824305625 : Int) = (3947172331183399654916096 : Int) * 1 * 3987987865078051824305625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2)) = N3.frac (3947172331183399654916096) (3987987865078051824305625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8033409081779491335626272679086674508662773128126377276397455766857852251783664381816458927197372513885273517111876473553186064341709237509389221668243408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3987987865078051824305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7951190205554159577587362800210935933188052478701255049124636989739200245804015958452899474294782746944514258777072441113468222348543918080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3947172331183399654916096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867 : Int) * 3987987865078051824305625 * (7951190205554159577587362800210935933188052478701255049124636989739200245804015958452899474294782746944514258777072441113468222348543918080000000000000000000000 : Int) = (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867 : Int) * 8033409081779491335626272679086674508662773128126377276397455766857852251783664381816458927197372513885273517111876473553186064341709237509389221668243408203125 * (3947172331183399654916096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))) = N3.frac (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867) (7951190205554159577587362800210935933188052478701255049124636989739200245804015958452899474294782746944514258777072441113468222348543918080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7951190205554159577587362800210935933188052478701255049124636989739200245804015958452899474294782746944514258777072441113468222348543918080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867 : Int) * (3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000 : Int) = (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867 : Int) * 1 * 7951190205554159577587362800210935933188052478701255049124636989739200245804015958452899474294782746944514258777072441113468222348543918080000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2)))) = N3.frac (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867) (3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G031082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G031082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G031082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448741540275 : Int) * 1099511627776 - (897483080549 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G031082P07LogUp - q11EdgeS002G031082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897483080549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (897483080549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (897483080549 : Int) = (1 : Int) * 1099511627776 * (897483080549 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082P07LogUp - q11EdgeS002G031082P07LogDown) / q11EdgeS002G031082P07LogDown) = N3.frac (1) (897483080549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31491317288474723274588577273882583148295242536129212042135159406666985850360124828134674303063525206483090138873255295783320575978127272 : Int) * 3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000 - (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867 : Int) * 155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625) * (505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 : Int) = (-102728641548536125485624838998329529173578041303909066608527092025185385854041209897899252646824147175438703357796597313499811323693523554120356387294797669403 : Int) * 155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 * 3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) = N3.frac (-102728641548536125485624838998329529173578041303909066608527092025185385854041209897899252646824147175438703357796597313499811323693523554120356387294797669403) (505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-102728641548536125485624838998329529173578041303909066608527092025185385854041209897899252646824147175438703357796597313499811323693523554120356387294797669403 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000) * (505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 : Int) = (247993317647191365046191598425185422656802007922995740567550922622525594694702090196031076776777492257145179063424319179468275593001700880841350441805508729829 : Int) * 505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) + ((q11EdgeS002G031082P07LogK : Rat) * L2.lo)) = N3.frac (247993317647191365046191598425185422656802007922995740567550922622525594694702090196031076776777492257145179063424319179468275593001700880841350441805508729829) (505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31491317288474723274588577273882583148295242536129212042135159406666985850360124828134674303063525206483090138873255295783320575978127272 : Int) * 3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000 + (934040335771138473026993486569821739403635844006594051986786443574359604869072814674968862274750611466632818448882064310090488307364266251187081867 : Int) * 155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625) * (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Int) = (-1883358428385470112336190068761915398578271589121115920550965914885793737254075169972097292056626176859094058706093330928068424634267509546772167191232417557009 : Int) * 155108922149369253033919540602453163481548944729499876929074618890048059578140321272984083310977210873413871289348693298838138580322265625 * 3975595102777079788793681400105467966594026239350627524562318494869600122902007979226449737147391373472257129388536220556734111174271959040000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) = N3.frac (-1883358428385470112336190068761915398578271589121115920550965914885793737254075169972097292056626176859094058706093330928068424634267509546772167191232417557009) (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897483080549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1883358428385470112336190068761915398578271589121115920550965914885793737254075169972097292056626176859094058706093330928068424634267509546772167191232417557009 : Int) * 897483080549 + (1 : Int) * 9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000) * (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Int) = (-1883358428375134108489218320397369331873470534486061464819975159389510191659095559041574183419668702320052134540234682909675119563972715306772167191232417557009 : Int) * 9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 * 897483080549 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) + ((q11EdgeS002G031082P07LogUp - q11EdgeS002G031082P07LogDown) / q11EdgeS002G031082P07LogDown)) = N3.frac (-1883358428375134108489218320397369331873470534486061464819975159389510191659095559041574183419668702320052134540234682909675119563972715306772167191232417557009) (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1883358428375134108489218320397369331873470534486061464819975159389510191659095559041574183419668702320052134540234682909675119563972715306772167191232417557009 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000) * (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Int) = (4546544156879869884603359420940217971190682291274106091996841170377009249291843685835177589633132705895514092568826032666175073877346317182158170935013167666671 : Int) * 9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) + ((q11EdgeS002G031082P07LogUp - q11EdgeS002G031082P07LogDown) / q11EdgeS002G031082P07LogDown)) + ((q11EdgeS002G031082P07LogK : Rat) * L2.hi)) = N3.frac (4546544156879869884603359420940217971190682291274106091996841170377009249291843685835177589633132705895514092568826032666175073877346317182158170935013167666671) (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (538892708865 : Int) * 505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 ≤ (247993317647191365046191598425185422656802007922995740567550922622525594694702090196031076776777492257145179063424319179468275593001700880841350441805508729829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165271868857130503319838501563891876252119632958513737805941132630687970967645202300748541384153695613402965403325736908337723813590341639631663938061996130304 rfl
  have hInt115 : (247993317647191365046191598425185422656802007922995740567550922622525594694702090196031076776777492257145179063424319179468275593001700880841350441805508729829 : Int) * 1099511627776 < ((538892708865 : Int)+1) * 505984831262537427664650360013423195748330612280988957671567808437949106551164651901548148364213447532832725558540973525402523240361885696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340712962405406924344811858449531319496210979322475219865626675807261135583519449600799606980059751919429760155215236617064799426771544056368336061938003869695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) + ((q11EdgeS002G031082P07LogK : Rat) * L2.lo))) = N3.frac (538892708865) 1099511627776 := root129_rdn_cert (538892708865 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((538892708868 : Int)-1) * 9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 < (4546544156879869884603359420940217971190682291274106091996841170377009249291843685835177589633132705895514092568826032666175073877346317182158170935013167666671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634375187400197324856427182834210134131068846088592898007936256091347681806620797546890304184739395833724949366200626159887554443100811535179893175442993053695 rfl
  have hInt119 : (4546544156879869884603359420940217971190682291274106091996841170377009249291843685835177589633132705895514092568826032666175073877346317182158170935013167666671 : Int) * 1099511627776 ≤ (538892708868 : Int) * 9276388573146519507185256600246091922052727891818130890645409821362400286771351951528382720010579871435266635239917847965712926073301237760000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8642013385746322182328829417411881787921659045729537992637473565271052604964731153981492415825840475601541685873717221805825371630200426224820106824557006946304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) + ((q11EdgeS002G031082P07LogUp - q11EdgeS002G031082P07LogDown) / q11EdgeS002G031082P07LogDown)) + ((q11EdgeS002G031082P07LogK : Rat) * L2.hi))) = N3.frac (538892708868) 1099511627776 := root129_rup_cert (538892708868 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082P07LogPositive.lo = N3.frac (538892708865) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G031082P07LogPositive.hi = N3.frac (134723177217) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (538892708865 : Int) * 1099511627776 = (538892708865 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) + ((q11EdgeS002G031082P07LogK : Rat) * L2.lo))) = q11EdgeS002G031082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (538892708868 : Int) * 274877906944 = (134723177217 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082P07LogY * q11EdgeS002G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P07LogY) * q11EdgeS002G031082P07LogP6) / ((1 : Rat) - (q11EdgeS002G031082P07LogY ^ 2))))) + ((q11EdgeS002G031082P07LogUp - q11EdgeS002G031082P07LogDown) / q11EdgeS002G031082P07LogDown)) + ((q11EdgeS002G031082P07LogK : Rat) * L2.hi))) = q11EdgeS002G031082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082P07LogValue : QI := ⟨((538892708865 : Rat) / 1099511627776), ((134723177217 : Rat) / 274877906944)⟩
theorem q11EdgeS002G031082P07LogValue_exact : logI q11EdgeS002G031082P07LogArgument = q11EdgeS002G031082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P07LogArgument q11EdgeS002G031082P07LogK q11EdgeS002G031082P07LogPositive q11EdgeS002G031082P07LogValue q11EdgeS002G031082P07LogK_exact q11EdgeS002G031082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P07LogArgument = N3.frac (1656596296110767288217632548254678649) (1014752773383716183329726753969140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1014752773383716183329726753969140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014752773383716183329726753969140624 rfl
  have hInt7 : (0 : Int) * 1014752773383716183329726753969140625 < (1656596296110767288217632548254678649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1656596296110767288217632548254678648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P07LogPositive.lo = N3.frac (538892708865) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G031082P07LogPositive.hi = N3.frac (134723177217) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G031082P07LogValue.lo = N3.frac (538892708865) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G031082P07LogValue.hi = N3.frac (134723177217) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (538892708865 : Int) * 1099511627776 = (538892708865 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G031082P07LogPositive.lo = q11EdgeS002G031082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (134723177217 : Int) * 274877906944 = (134723177217 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G031082P07LogPositive.hi = q11EdgeS002G031082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P07AtanMagnitude : Rat := ((1272028070625688843 : Rat) / 196318322250000000)
def q11EdgeS002G031082P07AtanReduced : Rat := ((196318322250000000 : Rat) / 1272028070625688843)
def q11EdgeS002G031082P07AtanRatio : Rat := ((-486754781625688843 : Rat) / 5284430604752755372)
def q11EdgeS002G031082P07AtanDown : Rat := ((-50638619589 : Rat) / 549755813888)
def q11EdgeS002G031082P07AtanUp : Rat := ((-101277239177 : Rat) / 1099511627776)
def q11EdgeS002G031082P07AtanIndex : Nat := 1
theorem q11EdgeS002G031082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P07AtanArgument = q11EdgeS002G031082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P07AtanArgument = N3.frac (1272028070625688843) (196318322250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (196318322250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196318322249999999 rfl
  have hInt5 : (0 : Int) * 196318322250000000 ≤ (1272028070625688843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1272028070625688843 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P07AtanMagnitude = N3.frac (1272028070625688843) (196318322250000000) := rfl
  have hInt8 : (196318322250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (196318322250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272028070625688843 : Int) * 196318322250000000 = (1272028070625688843 : Int) * 196318322250000000 := rfl
  have hBridge11 : q11EdgeS002G031082P07AtanArgument = q11EdgeS002G031082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P07AtanMagnitude = q11EdgeS002G031082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P07AtanMagnitude = N3.frac (1272028070625688843) (196318322250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (196318322250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196318322249999999 rfl
  have hInt5 : (1 : Int) * 196318322250000000 < (1272028070625688843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1075709748375688842 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (196318322250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 196318322250000000 * (1272028070625688843 : Int) = (196318322250000000 : Int) * 1 * (1272028070625688843 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P07AtanMagnitude) = N3.frac (196318322250000000) (1272028070625688843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P07AtanReduced = N3.frac (196318322250000000) (1272028070625688843) := rfl
  have hInt14 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (196318322250000000 : Int) * 1272028070625688843 = (196318322250000000 : Int) * 1272028070625688843 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P07AtanMagnitude) = q11EdgeS002G031082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P07AtanIndex_exact : atIdx q11EdgeS002G031082P07AtanReduced = q11EdgeS002G031082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P07AtanReduced = N3.frac (196318322250000000) (1272028070625688843) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1272028070625688843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272028070625688842 rfl
  have hInt12 : (1 : Int) * 1272028070625688843 ≤ (196318322250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298518507374311157 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G031082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1272028070625688843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272028070625688842 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (196318322250000000 : Int) * 8 < (3 : Int) * 1272028070625688843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2245537633877066528 rfl
  have hBridge25 : q11EdgeS002G031082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G031082P07AtanIndex]
theorem q11EdgeS002G031082P07AtanRatio_exact : (q11EdgeS002G031082P07AtanReduced - (q11EdgeS002G031082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P07AtanReduced * ((q11EdgeS002G031082P07AtanIndex : Rat) / 4)) = q11EdgeS002G031082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P07AtanReduced = N3.frac (196318322250000000) (1272028070625688843) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G031082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G031082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G031082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5088112282502755372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((196318322250000000 : Int) * 4 - (1 : Int) * 1272028070625688843) * (5088112282502755372 : Int) = (-486754781625688843 : Int) * 1272028070625688843 * 4 := rfl
  have hBridge16 : (q11EdgeS002G031082P07AtanReduced - ((q11EdgeS002G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-486754781625688843) (5088112282502755372) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196318322250000000 : Int) * (1 : Int) * (1272028070625688843 : Int) = (49079580562500000 : Int) * 1272028070625688843 * 4 := rfl
  have hBridge22 : (q11EdgeS002G031082P07AtanReduced * ((q11EdgeS002G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (49079580562500000) (1272028070625688843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1272028070625688843 + (49079580562500000 : Int) * 1) * (1272028070625688843 : Int) = (1321107651188188843 : Int) * 1 * 1272028070625688843 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P07AtanReduced * ((q11EdgeS002G031082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1321107651188188843) (1272028070625688843) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5088112282502755372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1272028070625688843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5284430604752755372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1321107651188188843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-486754781625688843 : Int) * 1272028070625688843 * (5284430604752755372 : Int) = (-486754781625688843 : Int) * 5088112282502755372 * (1321107651188188843 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P07AtanReduced - ((q11EdgeS002G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P07AtanReduced * ((q11EdgeS002G031082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-486754781625688843) (5284430604752755372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P07AtanRatio = N3.frac (-486754781625688843) (5284430604752755372) := rfl
  have hInt35 : (5284430604752755372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5284430604752755372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-486754781625688843 : Int) * 5284430604752755372 = (-486754781625688843 : Int) * 5284430604752755372 := rfl
  have hBridge38 : ((q11EdgeS002G031082P07AtanReduced - ((q11EdgeS002G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P07AtanReduced * ((q11EdgeS002G031082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P07AtanDown_exact : rdn q11EdgeS002G031082P07AtanRatio = q11EdgeS002G031082P07AtanDown := by
  have hBridge1 : q11EdgeS002G031082P07AtanRatio = N3.frac (-486754781625688843) (5284430604752755372) := rfl
  have hInt2 : 0 < (5284430604752755372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-101277239178 : Int) * 5284430604752755372 ≤ (-486754781625688843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4075434060356261048 rfl
  have hInt4 : (-486754781625688843 : Int) * 1099511627776 < ((-101277239178 : Int)+1) * 5284430604752755372 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1208996544396494323 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P07AtanRatio) = N3.frac (-101277239178) 1099511627776 := root129_rdn_cert (-101277239178 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101277239178 : Int) * 549755813888 = (-50638619589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P07AtanRatio) = q11EdgeS002G031082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P07AtanUp_exact : rup q11EdgeS002G031082P07AtanRatio = q11EdgeS002G031082P07AtanUp := by
  have hBridge1 : q11EdgeS002G031082P07AtanRatio = N3.frac (-486754781625688843) (5284430604752755372) := rfl
  have hInt2 : 0 < (5284430604752755372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-101277239177 : Int)-1) * 5284430604752755372 < (-486754781625688843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4075434060356261047 rfl
  have hInt4 : (-486754781625688843 : Int) * 1099511627776 ≤ (-101277239177 : Int) * 5284430604752755372 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1208996544396494324 rfl
  have hBridge5 : (rup q11EdgeS002G031082P07AtanRatio) = N3.frac (-101277239177) 1099511627776 := root129_rup_cert (-101277239177 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P07AtanUp = N3.frac (-101277239177) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101277239177 : Int) * 1099511627776 = (-101277239177 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P07AtanRatio) = q11EdgeS002G031082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P07AtanH0 : Rat := ((968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G031082P07AtanH1 : Rat := ((3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G031082P07AtanH2 : Rat := ((2112939632183850329872337826991243592337613747086364564328573629872787013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G031082P07AtanH3 : Rat := ((998197822880485702239861922933401634265588889111 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G031082P07AtanH4 : Rat := ((3301467575795315139681695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G031082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P07AtanP1 : Rat := ((2564269793879454528921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G031082P07AtanP2 : Rat := ((6575479575802580215431770635145658025424241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G031082P07AtanP3 : Rat := ((16861303656501845470658236986067297568252352851220151909828973961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G031082P07AtanP4 : Rat := ((43236931651796880253385550237172610355782058240852160557265387622296558837548030426081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G031082P07AtanP5 : Rat := ((110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G031082P07AtanP6 : Rat := ((284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G031082P07AtanH6_exact : hsum (-q11EdgeS002G031082P07AtanDown ^ 2) 6 0 = q11EdgeS002G031082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge8 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (-2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P07AtanH5_exact : hsum (-q11EdgeS002G031082P07AtanDown ^ 2) 5 1 = q11EdgeS002G031082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge8 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (-2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2564269793879454528921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH6)) = q11EdgeS002G031082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P07AtanDown ^ 2) 5 0 q11EdgeS002G031082P07AtanH6 q11EdgeS002G031082P07AtanH5 q11EdgeS002G031082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53d45050e5420b3e : q11EdgeS002G031082P07AtanH4 = N3.frac (3301467575795315139681695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanH4_exact : hsum (-q11EdgeS002G031082P07AtanDown ^ 2) 4 2 = q11EdgeS002G031082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge8 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (-2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P07AtanH4 = N3.frac (3301467575795315139681695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53d45050e5420b3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2564269793879454528921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2564269793879454528921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH5) = N3.frac (-2564269793879454528921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2564269793879454528921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3301467575795315139681695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH5)) = N3.frac (3301467575795315139681695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3301467575795315139681695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3301467575795315139681695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH5)) = q11EdgeS002G031082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P07AtanDown ^ 2) 4 1 q11EdgeS002G031082P07AtanH5 q11EdgeS002G031082P07AtanH4 q11EdgeS002G031082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c9820c860fbf2c4 : q11EdgeS002G031082P07AtanH3 = N3.frac (998197822880485702239861922933401634265588889111) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanH3_exact : hsum (-q11EdgeS002G031082P07AtanDown ^ 2) 3 3 = q11EdgeS002G031082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge8 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (-2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P07AtanH3 = N3.frac (998197822880485702239861922933401634265588889111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c9820c860fbf2c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P07AtanH4 = N3.frac (3301467575795315139681695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53d45050e5420b3e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2564269793879454528921 : Int) * (3301467575795315139681695 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-940650397787150575024485651291848821123533455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH4) = N3.frac (-940650397787150575024485651291848821123533455) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-940650397787150575024485651291848821123533455 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998197822880485702239861922933401634265588889111 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH4)) = N3.frac (998197822880485702239861922933401634265588889111) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998197822880485702239861922933401634265588889111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998197822880485702239861922933401634265588889111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH4)) = q11EdgeS002G031082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P07AtanDown ^ 2) 3 2 q11EdgeS002G031082P07AtanH4 q11EdgeS002G031082P07AtanH3 q11EdgeS002G031082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d4ca6c772ac08ee : q11EdgeS002G031082P07AtanH2 = N3.frac (2112939632183850329872337826991243592337613747086364564328573629872787013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanH2_exact : hsum (-q11EdgeS002G031082P07AtanDown ^ 2) 2 4 = q11EdgeS002G031082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge8 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (-2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P07AtanH2 = N3.frac (2112939632183850329872337826991243592337613747086364564328573629872787013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d4ca6c772ac08ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P07AtanH3 = N3.frac (998197822880485702239861922933401634265588889111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c9820c860fbf2c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2564269793879454528921 : Int) * (998197822880485702239861922933401634265588889111 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2559648525528663331513395718016049403465563268422898932296766211479231 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH3) = N3.frac (-2559648525528663331513395718016049403465563268422898932296766211479231) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2559648525528663331513395718016049403465563268422898932296766211479231 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2112939632183850329872337826991243592337613747086364564328573629872787013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH3)) = N3.frac (2112939632183850329872337826991243592337613747086364564328573629872787013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2112939632183850329872337826991243592337613747086364564328573629872787013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2112939632183850329872337826991243592337613747086364564328573629872787013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH3)) = q11EdgeS002G031082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P07AtanDown ^ 2) 2 3 q11EdgeS002G031082P07AtanH3 q11EdgeS002G031082P07AtanH2 q11EdgeS002G031082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e713a741e3f7fb5c : q11EdgeS002G031082P07AtanH1 = N3.frac (3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanH1_exact : hsum (-q11EdgeS002G031082P07AtanDown ^ 2) 1 5 = q11EdgeS002G031082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge8 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (-2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P07AtanH1 = N3.frac (3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e713a741e3f7fb5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P07AtanH2 = N3.frac (2112939632183850329872337826991243592337613747086364564328573629872787013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d4ca6c772ac08ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2564269793879454528921 : Int) * (2112939632183850329872337826991243592337613747086364564328573629872787013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5418147275099812352185480538366753337041702121646342277626459070083203292478233224675281702973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH2) = N3.frac (-5418147275099812352185480538366753337041702121646342277626459070083203292478233224675281702973) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5418147275099812352185480538366753337041702121646342277626459070083203292478233224675281702973 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH2)) = N3.frac (3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH2)) = q11EdgeS002G031082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P07AtanDown ^ 2) 1 4 q11EdgeS002G031082P07AtanH2 q11EdgeS002G031082P07AtanH1 q11EdgeS002G031082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a14514bfd492de2 : q11EdgeS002G031082P07AtanH0 = N3.frac (968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanH0_exact : hsum (-q11EdgeS002G031082P07AtanDown ^ 2) 0 6 = q11EdgeS002G031082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge8 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (-2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P07AtanH0 = N3.frac (968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a14514bfd492de2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P07AtanH1 = N3.frac (3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e713a741e3f7fb5c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2564269793879454528921 : Int) * (3196069811415131741545331671178952724840598491710495802970288665803635524597356752508944480948041 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2731861758847275659452300379567433719709058331216467723317649370707705832150144096759070795262885897385538419044264587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH1) = N3.frac (-2731861758847275659452300379567433719709058331216467723317649370707705832150144096759070795262885897385538419044264587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2731861758847275659452300379567433719709058331216467723317649370707705832150144096759070795262885897385538419044264587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH1)) = N3.frac (968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P07AtanDown ^ 2)) * q11EdgeS002G031082P07AtanH1)) = q11EdgeS002G031082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P07AtanDown ^ 2) 0 5 q11EdgeS002G031082P07AtanH1 q11EdgeS002G031082P07AtanH0 q11EdgeS002G031082P07AtanH1_exact hBridge33
theorem q11EdgeS002G031082P07AtanP0_exact : (q11EdgeS002G031082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51a6b2addf605514 : q11EdgeS002G031082P07AtanP1 = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanP1_exact : (q11EdgeS002G031082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P07AtanP1 = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_51a6b2addf605514
  have hBridge2 : q11EdgeS002G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge10 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2564269793879454528921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P07AtanP0 * (q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2564269793879454528921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2564269793879454528921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P07AtanP0 * (q11EdgeS002G031082P07AtanDown ^ 2)) = q11EdgeS002G031082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07AtanDown ^ 2) 0 q11EdgeS002G031082P07AtanP0 q11EdgeS002G031082P07AtanP1 q11EdgeS002G031082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a54a2618a445c6f6 : q11EdgeS002G031082P07AtanP2 = N3.frac (6575479575802580215431770635145658025424241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanP2_exact : (q11EdgeS002G031082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P07AtanP2 = N3.frac (6575479575802580215431770635145658025424241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a54a2618a445c6f6
  have hBridge2 : q11EdgeS002G031082P07AtanP1 = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_51a6b2addf605514
  have hBridge3 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge10 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2564269793879454528921 : Int) * (2564269793879454528921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6575479575802580215431770635145658025424241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P07AtanP1 * (q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (6575479575802580215431770635145658025424241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6575479575802580215431770635145658025424241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6575479575802580215431770635145658025424241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P07AtanP1 * (q11EdgeS002G031082P07AtanDown ^ 2)) = q11EdgeS002G031082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07AtanDown ^ 2) 1 q11EdgeS002G031082P07AtanP1 q11EdgeS002G031082P07AtanP2 q11EdgeS002G031082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e7fdd3680594924 : q11EdgeS002G031082P07AtanP3 = N3.frac (16861303656501845470658236986067297568252352851220151909828973961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanP3_exact : (q11EdgeS002G031082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P07AtanP3 = N3.frac (16861303656501845470658236986067297568252352851220151909828973961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e7fdd3680594924
  have hBridge2 : q11EdgeS002G031082P07AtanP2 = N3.frac (6575479575802580215431770635145658025424241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a54a2618a445c6f6
  have hBridge3 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge10 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6575479575802580215431770635145658025424241 : Int) * (2564269793879454528921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (16861303656501845470658236986067297568252352851220151909828973961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P07AtanP2 * (q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (16861303656501845470658236986067297568252352851220151909828973961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16861303656501845470658236986067297568252352851220151909828973961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (16861303656501845470658236986067297568252352851220151909828973961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P07AtanP2 * (q11EdgeS002G031082P07AtanDown ^ 2)) = q11EdgeS002G031082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07AtanDown ^ 2) 2 q11EdgeS002G031082P07AtanP2 q11EdgeS002G031082P07AtanP3 q11EdgeS002G031082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2728c15ecc8d32b : q11EdgeS002G031082P07AtanP4 = N3.frac (43236931651796880253385550237172610355782058240852160557265387622296558837548030426081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanP4_exact : (q11EdgeS002G031082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P07AtanP4 = N3.frac (43236931651796880253385550237172610355782058240852160557265387622296558837548030426081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b2728c15ecc8d32b
  have hBridge2 : q11EdgeS002G031082P07AtanP3 = N3.frac (16861303656501845470658236986067297568252352851220151909828973961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e7fdd3680594924
  have hBridge3 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge10 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16861303656501845470658236986067297568252352851220151909828973961 : Int) * (2564269793879454528921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (43236931651796880253385550237172610355782058240852160557265387622296558837548030426081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P07AtanP3 * (q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (43236931651796880253385550237172610355782058240852160557265387622296558837548030426081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43236931651796880253385550237172610355782058240852160557265387622296558837548030426081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (43236931651796880253385550237172610355782058240852160557265387622296558837548030426081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P07AtanP3 * (q11EdgeS002G031082P07AtanDown ^ 2)) = q11EdgeS002G031082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07AtanDown ^ 2) 3 q11EdgeS002G031082P07AtanP3 q11EdgeS002G031082P07AtanP4 q11EdgeS002G031082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9fd204967605de89 : q11EdgeS002G031082P07AtanP5 = N3.frac (110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanP5_exact : (q11EdgeS002G031082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P07AtanP5 = N3.frac (110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9fd204967605de89
  have hBridge2 : q11EdgeS002G031082P07AtanP4 = N3.frac (43236931651796880253385550237172610355782058240852160557265387622296558837548030426081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b2728c15ecc8d32b
  have hBridge3 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge10 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43236931651796880253385550237172610355782058240852160557265387622296558837548030426081 : Int) * (2564269793879454528921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P07AtanP4 * (q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P07AtanP4 * (q11EdgeS002G031082P07AtanDown ^ 2)) = q11EdgeS002G031082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07AtanDown ^ 2) 4 q11EdgeS002G031082P07AtanP4 q11EdgeS002G031082P07AtanP5 q11EdgeS002G031082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aecd418bbb5cdf77 : q11EdgeS002G031082P07AtanP6 = N3.frac (284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanP6_exact : (q11EdgeS002G031082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P07AtanP6 = N3.frac (284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aecd418bbb5cdf77
  have hBridge2 : q11EdgeS002G031082P07AtanP5 = N3.frac (110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9fd204967605de89
  have hBridge3 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50638619589 : Int) * (-50638619589 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2564269793879454528921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P07AtanDown ^ 2) = (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanDown) := pow_two q11EdgeS002G031082P07AtanDown
  have hBridge10 : (q11EdgeS002G031082P07AtanDown ^ 2) = N3.frac (2564269793879454528921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110871157814733249563215252182284346661511932701792110134534102984786047430316893036879590136313440767188601 : Int) * (2564269793879454528921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P07AtanP5 * (q11EdgeS002G031082P07AtanDown ^ 2)) = N3.frac (284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P07AtanP5 * (q11EdgeS002G031082P07AtanDown ^ 2)) = q11EdgeS002G031082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P07AtanDown ^ 2) 5 q11EdgeS002G031082P07AtanP5 q11EdgeS002G031082P07AtanP6 q11EdgeS002G031082P07AtanP5_exact hBridge19
def q11EdgeS002G031082P07AtanSeries : QI := ⟨((-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989 : Rat) / (5005 * 2 ^ 507)), ((-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G031082P07AtanShifted : QI := ⟨((30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283 : Rat) / (477313995361328125 * 2 ^ 507)), ((30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G031082P07AtanPositive : QI := ⟨((283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659 : Rat) / (477313995361328125 * 2 ^ 507)), ((283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G031082P07AtanValue : QI := ⟨((1558744198559 : Rat) / 1099511627776), ((1558744198561 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_06122863501866de : q11EdgeS002G031082P07AtanSeries.lo = N3.frac (-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db8447bb6b668fb0 : q11EdgeS002G031082P07AtanSeries.hi = N3.frac (-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanSeries_exact : atser q11EdgeS002G031082P07AtanRatio = q11EdgeS002G031082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P07AtanRatio q11EdgeS002G031082P07AtanDown q11EdgeS002G031082P07AtanUp q11EdgeS002G031082P07AtanH0 q11EdgeS002G031082P07AtanP6 q11EdgeS002G031082P07AtanSeries
    q11EdgeS002G031082P07AtanDown_exact q11EdgeS002G031082P07AtanUp_exact q11EdgeS002G031082P07AtanH0_exact q11EdgeS002G031082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P07AtanDown = N3.frac (-50638619589) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P07AtanUp = N3.frac (-101277239177) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P07AtanH0 = N3.frac (968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a14514bfd492de2
  have hBridge7 : q11EdgeS002G031082P07AtanP6 = N3.frac (284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aecd418bbb5cdf77
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-50638619589 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50638619588 rfl
  have hBridge11 : q11EdgeS002G031082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-50638619589 : Int) * (968133570920312692131103247687971210437455717293052138174928300109906878617541125368488449725101435492089775262115681653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-49024947609173867049755411074553617896526186345035996057783258926616001316528063270097844053569763216321757148134778766537693700617 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanH0) = N3.frac (-49024947609173867049755411074553617896526186345035996057783258926616001316528063270097844053569763216321757148134778766537693700617) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G031082P07AtanDown) = N3.frac (50638619589) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-50638619589) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (50638619589 : Int) * (284303560996762504074565392915802078498948542051126620799589801403079239467721194604885273704266593562327570303738080926016029521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14396739873113114104410979422367616959923771357413170739541482960494588060629368418309424536098500917643582194017645864705422572230112886869 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G031082P07AtanDown) * q11EdgeS002G031082P07AtanP6) = N3.frac (14396739873113114104410979422367616959923771357413170739541482960494588060629368418309424536098500917643582194017645864705422572230112886869) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14396739873113114104410979422367616959923771357413170739541482960494588060629368418309424536098500917643582194017645864705422572230112886869 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (14396739873113114104410979422367616959923771357413170739541482960494588060629368418309424536098500917643582194017645864705422572230112886869 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G031082P07AtanDown) * q11EdgeS002G031082P07AtanP6) / (13 : Rat)) = N3.frac (14396739873113114104410979422367616959923771357413170739541482960494588060629368418309424536098500917643582194017645864705422572230112886869) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-49024947609173867049755411074553617896526186345035996057783258926616001316528063270097844053569763216321757148134778766537693700617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (14396739873113114104410979422367616959923771357413170739541482960494588060629368418309424536098500917643582194017645864705422572230112886869 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanH0) - (((-q11EdgeS002G031082P07AtanDown) * q11EdgeS002G031082P07AtanP6) / (13 : Rat))) = N3.frac (-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-49024947609173867049755411074553617896526186345035996057783258926616001316528063270097844053569763216321757148134778766537693700617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (14396739873113114104410979422367616959923771357413170739541482960494588060629368418309424536098500917643582194017645864705422572230112886869 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-192619456152444966988227705143382697474240178196029838160125383835275125807733330761177180893062914741184912895628112460213275090178955796129136664564514859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanH0) + (((-q11EdgeS002G031082P07AtanDown) * q11EdgeS002G031082P07AtanP6) / (13 : Rat))) = N3.frac (-192619456152444966988227705143382697474240178196029838160125383835275125807733330761177180893062914741184912895628112460213275090178955796129136664564514859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-101277239177 : Int) * 549755813888 - (-50638619589 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G031082P07AtanUp - q11EdgeS002G031082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-192619456152444966988227705143382697474240178196029838160125383835275125807733330761177180893062914741184912895628112460213275090178955796129136664564514859 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanH0) + (((-q11EdgeS002G031082P07AtanDown) * q11EdgeS002G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P07AtanUp - q11EdgeS002G031082P07AtanDown)) = N3.frac (-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G031082P07AtanSeries.lo = N3.frac (-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06122863501866de
  have hBridge53 : q11EdgeS002G031082P07AtanSeries.hi = N3.frac (-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db8447bb6b668fb0
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanH0) - (((-q11EdgeS002G031082P07AtanDown) * q11EdgeS002G031082P07AtanP6) / (13 : Rat))) = q11EdgeS002G031082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G031082P07AtanDown * q11EdgeS002G031082P07AtanH0) + (((-q11EdgeS002G031082P07AtanDown) * q11EdgeS002G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P07AtanUp - q11EdgeS002G031082P07AtanDown)) = q11EdgeS002G031082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_08b6da70c13f8d68 : q11EdgeS002G031082P07AtanShifted.lo = N3.frac (30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e658541c2cc26e0 : q11EdgeS002G031082P07AtanShifted.hi = N3.frac (30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanShifted_exact : atanS q11EdgeS002G031082P07AtanReduced = q11EdgeS002G031082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P07AtanReduced q11EdgeS002G031082P07AtanRatio q11EdgeS002G031082P07AtanIndex q11EdgeS002G031082P07AtanSeries q11EdgeS002G031082P07AtanShifted
    q11EdgeS002G031082P07AtanIndex_exact q11EdgeS002G031082P07AtanRatio_exact q11EdgeS002G031082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G031082P07AtanSeries.lo = N3.frac (-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06122863501866de
  have hBridge9 : q11EdgeS002G031082P07AtanSeries.hi = N3.frac (-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db8447bb6b668fb0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-192619456152456052477930002241243093928395401261088979464070591976744572749612911593983865506745012998077708741334698018502668677494778971509753851487403989 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G031082P07AtanSeries.lo) = N3.frac (30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-192619456150537697518704811940493916451887297658887292541956660616274871830325495610689763055086580262933841445963203550269105150287388765089727745136050219 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G031082P07AtanSeries.hi) = N3.frac (30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G031082P07AtanShifted.lo = N3.frac (30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08b6da70c13f8d68
  have hBridge21 : q11EdgeS002G031082P07AtanShifted.hi = N3.frac (30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e658541c2cc26e0
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G031082P07AtanSeries.lo) = q11EdgeS002G031082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G031082P07AtanSeries.hi) = q11EdgeS002G031082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G031082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5bd8073f7cc9ff7d : q11EdgeS002G031082P07AtanPositive.lo = N3.frac (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_380bd433ebcc1063 : q11EdgeS002G031082P07AtanPositive.hi = N3.frac (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P07AtanPositive_exact : atanP q11EdgeS002G031082P07AtanMagnitude = q11EdgeS002G031082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P07AtanMagnitude q11EdgeS002G031082P07AtanReduced q11EdgeS002G031082P07AtanShifted q11EdgeS002G031082P07AtanPositive
    q11EdgeS002G031082P07AtanReduced_exact q11EdgeS002G031082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P07AtanMagnitude = N3.frac (1272028070625688843) (196318322250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (196318322250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196318322249999999 rfl
  have hInt7 : (1 : Int) * 196318322250000000 < (1272028070625688843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1075709748375688842 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P07AtanShifted.lo = N3.frac (30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08b6da70c13f8d68
  have hBridge24 : q11EdgeS002G031082P07AtanShifted.hi = N3.frac (30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e658541c2cc26e0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (30624076271620439853635282613682869446573438785072090243767812953947355129357332641378251423659098703155504391960565525953004909819993977846109522831981320158921413445061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P07AtanShifted.hi) = N3.frac (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (30624076271437491267798936920205778026235894983101326735556098163486410097928369214081773460944348971250072301271208822508728899512076347249689616900654853940796186868283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P07AtanShifted.lo) = N3.frac (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P07AtanPositive.lo = N3.frac (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bd8073f7cc9ff7d
  have hBridge46 : q11EdgeS002G031082P07AtanPositive.hi = N3.frac (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_380bd433ebcc1063
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P07AtanShifted.hi) = q11EdgeS002G031082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P07AtanShifted.lo) = q11EdgeS002G031082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P07AtanValue_exact : atanI q11EdgeS002G031082P07AtanArgument = q11EdgeS002G031082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P07AtanArgument q11EdgeS002G031082P07AtanMagnitude q11EdgeS002G031082P07AtanPositive q11EdgeS002G031082P07AtanValue
    q11EdgeS002G031082P07AtanMagnitude_exact q11EdgeS002G031082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P07AtanArgument = N3.frac (1272028070625688843) (196318322250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (196318322250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196318322249999999 rfl
  have hInt7 : (0 : Int) * 196318322250000000 ≤ (1272028070625688843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1272028070625688843 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P07AtanPositive.lo = N3.frac (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bd8073f7cc9ff7d
  have hBridge10 : q11EdgeS002G031082P07AtanPositive.hi = N3.frac (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_380bd433ebcc1063
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1558744198559 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101061813252053151636299856528499741023301807238424143830566046703260729076635068241223788361880993062434364350027063954044190358257115168528652445757572440225656428560384 rfl
  have hInt13 : (283522150107238296718263705937008841395025856108752868494944512440375251671107913297866078379128001875819604467602329092241293259935486916889998495541159740814995141081659 : Int) * 1099511627776 < ((1558744198559 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 98929885875390574674930788400969665188176384173264567978074984758179085999114396446163501824778556577948788165334729935129788755660809541333521389506427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P07AtanPositive.lo) = N3.frac (1558744198559) 1099511627776 := root129_rdn_cert (1558744198559 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1558744198561 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102224212636313130350031996491828183863273535180011061784845238472157238883164515543011805174971835600871216322142269100815254465563360545262656425876171359772639003410431 rfl
  have hInt17 : (283522150107421245305100010126123151446919553135370979034213618187894640261580081882469755417221498931161973009224983543887485032820213516932288297042075830582431236834757 : Int) * 1099511627776 ≤ (1558744198561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97767486491130595961198648437641222348204656231677650023795792989282576192584949144375485011687714039511936193219524788358724648354564164599517409387828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G031082P07AtanPositive.hi) = N3.frac (1558744198561) 1099511627776 := root129_rup_cert (1558744198561 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P07AtanValue.lo = N3.frac (1558744198559) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082P07AtanValue.hi = N3.frac (1558744198561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1558744198559 : Int) * 1099511627776 = (1558744198559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P07AtanPositive.lo) = q11EdgeS002G031082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1558744198561 : Int) * 1099511627776 = (1558744198561 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P07AtanPositive.hi) = q11EdgeS002G031082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P07 : EV := ⟨⟨((-372192755143 : Rat) / 549755813888), ((-744385510283 : Rat) / 1099511627776)⟩, ⟨((538892708865 : Rat) / 2199023255552), ((134723177217 : Rat) / 549755813888)⟩, ⟨((1558744198559 : Rat) / 1099511627776), ((1558744198561 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082P07AtU_exact : edge q11EdgeS002G031082P07U q11EdgeS002G031082Y = q11EdgeS002G031082P07 := by
  refine q11Edge082_exact q11EdgeS002G031082P07U q11EdgeS002G031082Y q11EdgeS002G031082P07LogArgument q11EdgeS002G031082P07AtanArgument q11EdgeS002G031082P07LogValue q11EdgeS002G031082P07AtanValue q11EdgeS002G031082P07
    q11EdgeS002G031082P07LogArgument_exact q11EdgeS002G031082P07AtanArgument_exact q11EdgeS002G031082P07LogValue_exact q11EdgeS002G031082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P07U = N3.frac (1272028070625688843) (1007349379998675625) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (1007349379998675625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007349379998675624 rfl
  have hInt18 : (0 : Int) * 1007349379998675625 ≤ (1272028070625688843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1272028070625688843 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P07LogValue.lo = N3.frac (538892708865) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G031082P07LogValue.hi = N3.frac (134723177217) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (538892708865 : Int) * (2199023255552 : Int) = (538892708865 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.lo) = N3.frac (538892708865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (134723177217 : Int) * (549755813888 : Int) = (134723177217 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.hi) = N3.frac (134723177217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P07AtanValue.lo = N3.frac (1558744198559) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082P07AtanValue.hi = N3.frac (1558744198561) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((538892708865 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1660130546687 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1660130546687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1007349379998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1272028070625688843 : Int) * (-1660130546687 : Int) * (2215184713082976426335928320000 : Int) = (-2111732656289034665075546513141 : Int) * 1007349379998675625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.lo) - (1 : Rat))) = N3.frac (-2111732656289034665075546513141) (2215184713082976426335928320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1558744198559 : Int) * (13844904456768602664599552 : Int) = (3825125573475296845471875 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P07AtanValue.lo) = N3.frac (3825125573475296845471875) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2111732656289034665075546513141 : Int) * 13844904456768602664599552 + (3825125573475296845471875 : Int) * 2215184713082976426335928320000) * (2215184713082976426335928320000 : Int) = (-1499712564532987169800046513141 : Int) * 2215184713082976426335928320000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P07AtanValue.lo)) = N3.frac (-1499712564532987169800046513141) (2215184713082976426335928320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((134723177217 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-415032636671 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.hi) - (1 : Rat)) = N3.frac (-415032636671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1007349379998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (553796178270744106583982080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1272028070625688843 : Int) * (-415032636671 : Int) * (553796178270744106583982080000 : Int) = (-527933164071304645215917361653 : Int) * 1007349379998675625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.hi) - (1 : Rat))) = N3.frac (-527933164071304645215917361653) (553796178270744106583982080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1558744198561 : Int) * (13844904456768602664599552 : Int) = (3825125573480204803528125 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P07AtanValue.hi) = N3.frac (3825125573480204803528125) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (553796178270744106583982080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (553796178270744106583982080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-527933164071304645215917361653 : Int) * 13844904456768602664599552 + (3825125573480204803528125 : Int) * 553796178270744106583982080000) * (553796178270744106583982080000 : Int) = (-374928141132096453074792361653 : Int) * 553796178270744106583982080000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P07AtanValue.hi)) = N3.frac (-374928141132096453074792361653) (553796178270744106583982080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2215184713082976426335928320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-744385510286 : Int) * 2215184713082976426335928320000 ≤ (-1499712564532987169800046513141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233739063206241634544814915584 rfl
  have hInt80 : (-1499712564532987169800046513141 : Int) * 1099511627776 < ((-744385510286 : Int)+1) * 2215184713082976426335928320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981445649876734791791113404415 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P07AtanValue.lo))) = N3.frac (-744385510286) 1099511627776 := root129_rdn_cert (-744385510286 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (553796178270744106583982080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-744385510283 : Int)-1) * 553796178270744106583982080000 < (-374928141132096453074792361653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215653928202234887210398646271 rfl
  have hInt84 : (-374928141132096453074792361653 : Int) * 1099511627776 ≤ (-744385510283 : Int) * 553796178270744106583982080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338142250068509219373583433728 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P07AtanValue.hi))) = N3.frac (-744385510283) 1099511627776 := root129_rup_cert (-744385510283 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P07.g.lo = N3.frac (-372192755143) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-744385510286 : Int) * 549755813888 = (-372192755143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P07AtanValue.lo))) = q11EdgeS002G031082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P07.g.hi = N3.frac (-744385510283) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-744385510283 : Int) * 1099511627776 = (-744385510283 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P07AtanValue.hi))) = q11EdgeS002G031082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P07.l.lo = N3.frac (538892708865) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (538892708865 : Int) * 2199023255552 = (538892708865 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.lo) = q11EdgeS002G031082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P07.l.hi = N3.frac (134723177217) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (134723177217 : Int) * 549755813888 = (134723177217 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P07LogValue.hi) = q11EdgeS002G031082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P07.a.lo = N3.frac (1558744198559) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1558744198559 : Int) * 1099511627776 = (1558744198559 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082P07AtanValue.lo = q11EdgeS002G031082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P07.a.hi = N3.frac (1558744198561) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1558744198561 : Int) * 1099511627776 = (1558744198561 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082P07AtanValue.hi = q11EdgeS002G031082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P07_exact : edge (q11EdgeS002G031082X - pinnedEdge 7) q11EdgeS002G031082Y = q11EdgeS002G031082P07 := by
  rw [q11EdgeS002G031082P07U_exact]
  exact q11EdgeS002G031082P07AtU_exact

end Li2Lean.P0.Q11Data
end
