/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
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
def q11EdgeS003G002082P06U : Rat := ((6980931090643325543409 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082P06LogArgument : Rat := ((49897589761539164481566433126422485143341281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082P06AtanArgument : Rat := ((6980931090643325543409 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082P06U_exact : q11EdgeS003G002082X - pinnedEdge 6 = q11EdgeS003G002082P06U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (32 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (6980931090643325543409 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 6) = N3.frac (6980931090643325543409) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P06U = N3.frac (6980931090643325543409) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6980931090643325543409 : Int) * 5044400025523104205000 = (6980931090643325543409 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 6) = q11EdgeS003G002082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P06LogArgument_exact : q11EdgeS003G002082P06U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P06LogArgument := by
  have hBridge1 : q11EdgeS003G002082P06U = N3.frac (6980931090643325543409) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6980931090643325543409 : Int) * (6980931090643325543409 : Int) * (25445971617497494354832848259288682025000000 : Int) = (48733398892310610674363933126422485143341281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082P06U * q11EdgeS003G002082P06U) = N3.frac (48733398892310610674363933126422485143341281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06U ^ 2) = (q11EdgeS003G002082P06U * q11EdgeS003G002082P06U) := pow_two q11EdgeS003G002082P06U
  have hBridge8 : (q11EdgeS003G002082P06U ^ 2) = N3.frac (48733398892310610674363933126422485143341281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48733398892310610674363933126422485143341281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (49897589761539164481566433126422485143341281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P06U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (49897589761539164481566433126422485143341281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P06LogArgument = N3.frac (49897589761539164481566433126422485143341281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49897589761539164481566433126422485143341281 : Int) * 25445971617497494354832848259288682025000000 = (49897589761539164481566433126422485143341281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082P06U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P06AtanArgument_exact : q11EdgeS003G002082P06U / q11EdgeS003G002082Y = q11EdgeS003G002082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P06U = N3.frac (6980931090643325543409) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6980931090643325543409 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (6980931090643325543409 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P06U / q11EdgeS003G002082Y) = N3.frac (6980931090643325543409) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P06AtanArgument = N3.frac (6980931090643325543409) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6980931090643325543409 : Int) * 1078976769550000000000 = (6980931090643325543409 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P06U / q11EdgeS003G002082Y) = q11EdgeS003G002082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P06LogK : Int := 1
def q11EdgeS003G002082P06LogDown : Rat := ((539014396517 : Rat) / 549755813888)
def q11EdgeS003G002082P06LogUp : Rat := ((1078028793035 : Rat) / 1099511627776)
def q11EdgeS003G002082P06LogY : Rat := ((-10741417371 : Rat) / 1088770210405)
theorem q11EdgeS003G002082P06LogK_exact : logRed q11EdgeS003G002082P06LogArgument = q11EdgeS003G002082P06LogK := by
  have hBridge1 : q11EdgeS003G002082P06LogArgument = N3.frac (49897589761539164481566433126422485143341281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1394608077552593509663608502092997559694879 : Int) * 49897589761539164481566433126422485143341281 + (2734718987267806938294911657243422913031157 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P06LogArgument.num = (49897589761539164481566433126422485143341281 : Int) ∧ q11EdgeS003G002082P06LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (-1394608077552593509663608502092997559694879) (2734718987267806938294911657243422913031157) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49897589761539164481566433126422485143341281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49897589761539164481566433126422485143341281 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49897589761539164481566433126422485143341281 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50891943234994988709665696518577364050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49897589761539164481566433126422485143341281 : Int) * 1 * (50891943234994988709665696518577364050000000 : Int) = (49897589761539164481566433126422485143341281 : Int) * 25445971617497494354832848259288682025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P06LogArgument / pow2z (1 : Int)) = N3.frac (49897589761539164481566433126422485143341281) (50891943234994988709665696518577364050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50891943234994988709665696518577364050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50891943234994988709665696518577364049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49897589761539164481566433126422485143341281 : Int) * 3 ≤ (4 : Int) * 50891943234994988709665696518577364050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53875003655362461393963486695042000769976157 rfl
  have hBridge42 : (q11EdgeS003G002082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50891943234994988709665696518577364050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50891943234994988709665696518577364049999999 rfl
  have hInt45 : (2 : Int) * 50891943234994988709665696518577364050000000 ≤ (49897589761539164481566433126422485143341281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47908882814627516025367906342112727330023843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49897589761539164481566433126422485143341281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G002082P06LogDown_exact : rdn (q11EdgeS003G002082P06LogArgument / pow2z q11EdgeS003G002082P06LogK) = q11EdgeS003G002082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogArgument = N3.frac (49897589761539164481566433126422485143341281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50891943234994988709665696518577364050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49897589761539164481566433126422485143341281 : Int) * 1 * (50891943234994988709665696518577364050000000 : Int) = (49897589761539164481566433126422485143341281 : Int) * 25445971617497494354832848259288682025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P06LogArgument / pow2z q11EdgeS003G002082P06LogK) = N3.frac (49897589761539164481566433126422485143341281) (50891943234994988709665696518577364050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50891943234994988709665696518577364050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1078028793034 : Int) * 50891943234994988709665696518577364050000000 ≤ (49897589761539164481566433126422485143341281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32509308582744165560143909867626532107021056 rfl
  have hInt18 : (49897589761539164481566433126422485143341281 : Int) * 1099511627776 < ((1078028793034 : Int)+1) * 50891943234994988709665696518577364050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18382634652250823149521786650950831942978943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P06LogArgument / pow2z q11EdgeS003G002082P06LogK)) = N3.frac (1078028793034) 1099511627776 := root129_rdn_cert (1078028793034 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P06LogDown = N3.frac (539014396517) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078028793034 : Int) * 549755813888 = (539014396517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P06LogArgument / pow2z q11EdgeS003G002082P06LogK)) = q11EdgeS003G002082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P06LogUp_exact : rup (q11EdgeS003G002082P06LogArgument / pow2z q11EdgeS003G002082P06LogK) = q11EdgeS003G002082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogArgument = N3.frac (49897589761539164481566433126422485143341281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50891943234994988709665696518577364050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49897589761539164481566433126422485143341281 : Int) * 1 * (50891943234994988709665696518577364050000000 : Int) = (49897589761539164481566433126422485143341281 : Int) * 25445971617497494354832848259288682025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P06LogArgument / pow2z q11EdgeS003G002082P06LogK) = N3.frac (49897589761539164481566433126422485143341281) (50891943234994988709665696518577364050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50891943234994988709665696518577364050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1078028793035 : Int)-1) * 50891943234994988709665696518577364050000000 < (49897589761539164481566433126422485143341281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32509308582744165560143909867626532107021055 rfl
  have hInt18 : (49897589761539164481566433126422485143341281 : Int) * 1099511627776 ≤ (1078028793035 : Int) * 50891943234994988709665696518577364050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18382634652250823149521786650950831942978944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P06LogArgument / pow2z q11EdgeS003G002082P06LogK)) = N3.frac (1078028793035) 1099511627776 := root129_rup_cert (1078028793035 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P06LogUp = N3.frac (1078028793035) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078028793035 : Int) * 1099511627776 = (1078028793035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P06LogArgument / pow2z q11EdgeS003G002082P06LogK)) = q11EdgeS003G002082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P06LogY_exact : logCoordinate q11EdgeS003G002082P06LogDown = q11EdgeS003G002082P06LogY := by
  have hBridge1 : q11EdgeS003G002082P06LogDown = N3.frac (539014396517) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((539014396517 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-10741417371 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P06LogDown - (1 : Rat)) = N3.frac (-10741417371) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((539014396517 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1088770210405 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P06LogDown + (1 : Rat)) = N3.frac (1088770210405) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10741417371 : Int) * 549755813888 * (1088770210405 : Int) = (-10741417371 : Int) * 549755813888 * (1088770210405 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P06LogDown - (1 : Rat)) / (q11EdgeS003G002082P06LogDown + (1 : Rat))) = N3.frac (-10741417371) (1088770210405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P06LogDown = ((q11EdgeS003G002082P06LogDown - (1 : Rat)) / (q11EdgeS003G002082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P06LogDown = N3.frac (-10741417371) (1088770210405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt23 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10741417371 : Int) * 1088770210405 = (-10741417371 : Int) * 1088770210405 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P06LogDown = q11EdgeS003G002082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P06LogH0 : Rat := ((180246613179308113368511448696678987961728214633784622373055800192831202066613453566083381959308091016979768281217273004732 : Rat) / 180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125)
def q11EdgeS003G002082P06LogH1 : Rat := ((152056827847778106702422358134299929308210045435088653485781214190888859299578619413600640427195981 : Rat) / 456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375)
def q11EdgeS003G002082P06LogH2 : Rat := ((25654779924076283260092046896930394764181148398635970566361653299207675872 : Rat) / 128264981698359664826776054734676890155378052690098369575859139989266203125)
def q11EdgeS003G002082P06LogH3 : Rat := ((15458611482795237922311635907058111459735114663367 : Rat) / 108202088633476968703835834089531697963372108448125)
def q11EdgeS003G002082P06LogH4 : Rat := ((13040664684143069857869044 : Rat) / 117356636535469449056138475)
def q11EdgeS003G002082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P06LogP1 : Rat := ((115378047138020551641 : Rat) / 1185420571065347970264025)
def q11EdgeS003G002082P06LogP2 : Rat := ((13312093761383292407452122929285947792881 : Rat) / 1405221930304895697452413429734177895628209200625)
def q11EdgeS003G002082P06LogP3 : Rat := ((1535923381506630820844590830902280706883161632009962032667721 : Rat) / 1665778983095580062685403308242557015004909775196082721764404415445015625)
def q11EdgeS003G002082P06LogP4 : Rat := ((177211840311859974052911064175915463818021979215687498057532652277151515274280161 : Rat) / 1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625)
def q11EdgeS003G002082P06LogP5 : Rat := ((20446356064917150700855268342839522251894744747326384897006236061435617178099401265320752240402294201 : Rat) / 2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625)
def q11EdgeS003G002082P06LogP6 : Rat := ((2359060633858763407797533237751724419016452472053433988481750466948505196865171139188612328639874826256216740383995333841 : Rat) / 2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625)
theorem q11EdgeS003G002082P06LogH6_exact : hsum (q11EdgeS003G002082P06LogY ^ 2) 6 0 = q11EdgeS003G002082P06LogH6 := by
  have hBridge1 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt2 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge6 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge8 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P06LogH5_exact : hsum (q11EdgeS003G002082P06LogY ^ 2) 5 1 = q11EdgeS003G002082P06LogH5 := by
  have hBridge1 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt2 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge6 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge8 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115378047138020551641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1185420571065347970264025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH6)) = q11EdgeS003G002082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 5 0 q11EdgeS003G002082P06LogH6 q11EdgeS003G002082P06LogH5 q11EdgeS003G002082P06LogH6_exact hBridge32
theorem q11EdgeS003G002082P06LogH4_exact : hsum (q11EdgeS003G002082P06LogY ^ 2) 4 2 = q11EdgeS003G002082P06LogH4 := by
  have hBridge1 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt2 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge6 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge8 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogH4 = N3.frac (13040664684143069857869044) (117356636535469449056138475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13039626281718827672904275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115378047138020551641 : Int) * (1 : Int) * (13039626281718827672904275 : Int) = (115378047138020551641 : Int) * 1185420571065347970264025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH5) = N3.frac (115378047138020551641) (13039626281718827672904275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13039626281718827672904275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117356636535469449056138475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13039626281718827672904275 + (115378047138020551641 : Int) * 9) * (117356636535469449056138475 : Int) = (13040664684143069857869044 : Int) * 9 * 13039626281718827672904275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH5)) = N3.frac (13040664684143069857869044) (117356636535469449056138475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117356636535469449056138475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117356636535469449056138475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13040664684143069857869044 : Int) * 117356636535469449056138475 = (13040664684143069857869044 : Int) * 117356636535469449056138475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH5)) = q11EdgeS003G002082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 4 1 q11EdgeS003G002082P06LogH5 q11EdgeS003G002082P06LogH4 q11EdgeS003G002082P06LogH5_exact hBridge32
theorem q11EdgeS003G002082P06LogH3_exact : hsum (q11EdgeS003G002082P06LogY ^ 2) 3 3 = q11EdgeS003G002082P06LogH3 := by
  have hBridge1 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt2 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge6 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge8 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogH3 = N3.frac (15458611482795237922311635907058111459735114663367) (108202088633476968703835834089531697963372108448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P06LogH4 = N3.frac (13040664684143069857869044) (117356636535469449056138475) := rfl
  have hInt19 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117356636535469449056138475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15457441233353852671976547727075956851910301206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115378047138020551641 : Int) * (13040664684143069857869044 : Int) * (15457441233353852671976547727075956851910301206875 : Int) = (167178491626464333584025711736372546401922356 : Int) * 1185420571065347970264025 * 117356636535469449056138475 := rfl
  have hBridge23 : ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH4) = N3.frac (167178491626464333584025711736372546401922356) (15457441233353852671976547727075956851910301206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15457441233353852671976547727075956851910301206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108202088633476968703835834089531697963372108448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15457441233353852671976547727075956851910301206875 + (167178491626464333584025711736372546401922356 : Int) * 7) * (108202088633476968703835834089531697963372108448125 : Int) = (15458611482795237922311635907058111459735114663367 : Int) * 7 * 15457441233353852671976547727075956851910301206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH4)) = N3.frac (15458611482795237922311635907058111459735114663367) (108202088633476968703835834089531697963372108448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108202088633476968703835834089531697963372108448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108202088633476968703835834089531697963372108448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15458611482795237922311635907058111459735114663367 : Int) * 108202088633476968703835834089531697963372108448125 = (15458611482795237922311635907058111459735114663367 : Int) * 108202088633476968703835834089531697963372108448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH4)) = q11EdgeS003G002082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 3 2 q11EdgeS003G002082P06LogH4 q11EdgeS003G002082P06LogH3 q11EdgeS003G002082P06LogH4_exact hBridge32
theorem q11EdgeS003G002082P06LogH2_exact : hsum (q11EdgeS003G002082P06LogY ^ 2) 2 4 = q11EdgeS003G002082P06LogH2 := by
  have hBridge1 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt2 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge6 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge8 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogH2 = N3.frac (25654779924076283260092046896930394764181148398635970566361653299207675872) (128264981698359664826776054734676890155378052690098369575859139989266203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P06LogH3 = N3.frac (15458611482795237922311635907058111459735114663367) (108202088633476968703835834089531697963372108448125) := rfl
  have hInt19 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108202088633476968703835834089531697963372108448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128264981698359664826776054734676890155378052690098369575859139989266203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115378047138020551641 : Int) * (15458611482795237922311635907058111459735114663367 : Int) * (128264981698359664826776054734676890155378052690098369575859139989266203125 : Int) = (1783584404350294736835949995016733105537860616296651189825301354435247 : Int) * 1185420571065347970264025 * 108202088633476968703835834089531697963372108448125 := rfl
  have hBridge23 : ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH3) = N3.frac (1783584404350294736835949995016733105537860616296651189825301354435247) (128264981698359664826776054734676890155378052690098369575859139989266203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128264981698359664826776054734676890155378052690098369575859139989266203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128264981698359664826776054734676890155378052690098369575859139989266203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128264981698359664826776054734676890155378052690098369575859139989266203125 + (1783584404350294736835949995016733105537860616296651189825301354435247 : Int) * 5) * (128264981698359664826776054734676890155378052690098369575859139989266203125 : Int) = (25654779924076283260092046896930394764181148398635970566361653299207675872 : Int) * 5 * 128264981698359664826776054734676890155378052690098369575859139989266203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH3)) = N3.frac (25654779924076283260092046896930394764181148398635970566361653299207675872) (128264981698359664826776054734676890155378052690098369575859139989266203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128264981698359664826776054734676890155378052690098369575859139989266203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128264981698359664826776054734676890155378052690098369575859139989266203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25654779924076283260092046896930394764181148398635970566361653299207675872 : Int) * 128264981698359664826776054734676890155378052690098369575859139989266203125 = (25654779924076283260092046896930394764181148398635970566361653299207675872 : Int) * 128264981698359664826776054734676890155378052690098369575859139989266203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH3)) = q11EdgeS003G002082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 2 3 q11EdgeS003G002082P06LogH3 q11EdgeS003G002082P06LogH2 q11EdgeS003G002082P06LogH3_exact hBridge32
theorem q11EdgeS003G002082P06LogH1_exact : hsum (q11EdgeS003G002082P06LogY ^ 2) 1 5 = q11EdgeS003G002082P06LogH1 := by
  have hBridge1 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt2 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge6 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge8 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogH1 = N3.frac (152056827847778106702422358134299929308210045435088653485781214190888859299578619413600640427195981) (456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P06LogH2 = N3.frac (25654779924076283260092046896930394764181148398635970566361653299207675872) (128264981698359664826776054734676890155378052690098369575859139989266203125) := rfl
  have hInt19 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128264981698359664826776054734676890155378052690098369575859139989266203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152047947852555919852265605111927559955902101169654501557908627455240254210950061974492415530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115378047138020551641 : Int) * (25654779924076283260092046896930394764181148398635970566361653299207675872 : Int) * (152047947852555919852265605111927559955902101169654501557908627455240254210950061974492415530078125 : Int) = (2959998407395616718917674124123117435981421811383975957528911882868362876185813036074965705952 : Int) * 1185420571065347970264025 * 128264981698359664826776054734676890155378052690098369575859139989266203125 := rfl
  have hBridge23 : ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH2) = N3.frac (2959998407395616718917674124123117435981421811383975957528911882868362876185813036074965705952) (152047947852555919852265605111927559955902101169654501557908627455240254210950061974492415530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152047947852555919852265605111927559955902101169654501557908627455240254210950061974492415530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152047947852555919852265605111927559955902101169654501557908627455240254210950061974492415530078125 + (2959998407395616718917674124123117435981421811383975957528911882868362876185813036074965705952 : Int) * 3) * (456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375 : Int) = (152056827847778106702422358134299929308210045435088653485781214190888859299578619413600640427195981 : Int) * 3 * 152047947852555919852265605111927559955902101169654501557908627455240254210950061974492415530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH2)) = N3.frac (152056827847778106702422358134299929308210045435088653485781214190888859299578619413600640427195981) (456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152056827847778106702422358134299929308210045435088653485781214190888859299578619413600640427195981 : Int) * 456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375 = (152056827847778106702422358134299929308210045435088653485781214190888859299578619413600640427195981 : Int) * 456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH2)) = q11EdgeS003G002082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 1 4 q11EdgeS003G002082P06LogH2 q11EdgeS003G002082P06LogH1 q11EdgeS003G002082P06LogH2_exact hBridge32
theorem q11EdgeS003G002082P06LogH0_exact : hsum (q11EdgeS003G002082P06LogY ^ 2) 0 6 = q11EdgeS003G002082P06LogH0 := by
  have hBridge1 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt2 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge6 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge8 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P06LogH0 = N3.frac (180246613179308113368511448696678987961728214633784622373055800192831202066613453566083381959308091016979768281217273004732) (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P06LogH1 = N3.frac (152056827847778106702422358134299929308210045435088653485781214190888859299578619413600640427195981) (456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375) := rfl
  have hInt19 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115378047138020551641 : Int) * (152056827847778106702422358134299929308210045435088653485781214190888859299578619413600640427195981 : Int) * (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 : Int) = (5848006617026272833671335637966994285495825304849416030765929524826954170834808955848867020251156767953860732146051607 : Int) * 1185420571065347970264025 * 456143843557667759556796815335782679867706303508963504673725882365720762632850185923477246590234375 := rfl
  have hBridge23 : ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH1) = N3.frac (5848006617026272833671335637966994285495825304849416030765929524826954170834808955848867020251156767953860732146051607) (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 + (5848006617026272833671335637966994285495825304849416030765929524826954170834808955848867020251156767953860732146051607 : Int) * 1) * (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 : Int) = (180246613179308113368511448696678987961728214633784622373055800192831202066613453566083381959308091016979768281217273004732 : Int) * 1 * 180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH1)) = N3.frac (180246613179308113368511448696678987961728214633784622373055800192831202066613453566083381959308091016979768281217273004732) (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180246613179308113368511448696678987961728214633784622373055800192831202066613453566083381959308091016979768281217273004732 : Int) * 180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 = (180246613179308113368511448696678987961728214633784622373055800192831202066613453566083381959308091016979768281217273004732 : Int) * 180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P06LogY ^ 2) * q11EdgeS003G002082P06LogH1)) = q11EdgeS003G002082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 0 5 q11EdgeS003G002082P06LogH1 q11EdgeS003G002082P06LogH0 q11EdgeS003G002082P06LogH1_exact hBridge32
theorem q11EdgeS003G002082P06LogP0_exact : (q11EdgeS003G002082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P06LogP0 := by
  have hBridge1 : q11EdgeS003G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P06LogP1_exact : (q11EdgeS003G002082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P06LogP1 := by
  have hBridge1 : q11EdgeS003G002082P06LogP1 = N3.frac (115378047138020551641) (1185420571065347970264025) := rfl
  have hBridge2 : q11EdgeS003G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt4 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge8 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge10 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (115378047138020551641 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1 * 1185420571065347970264025 := rfl
  have hBridge15 : (q11EdgeS003G002082P06LogP0 * (q11EdgeS003G002082P06LogY ^ 2)) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115378047138020551641 : Int) * 1185420571065347970264025 = (115378047138020551641 : Int) * 1185420571065347970264025 := rfl
  have hBridge19 : (q11EdgeS003G002082P06LogP0 * (q11EdgeS003G002082P06LogY ^ 2)) = q11EdgeS003G002082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 0 q11EdgeS003G002082P06LogP0 q11EdgeS003G002082P06LogP1 q11EdgeS003G002082P06LogP0_exact hBridge19
theorem q11EdgeS003G002082P06LogP2_exact : (q11EdgeS003G002082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P06LogP2 := by
  have hBridge1 : q11EdgeS003G002082P06LogP2 = N3.frac (13312093761383292407452122929285947792881) (1405221930304895697452413429734177895628209200625) := rfl
  have hBridge2 : q11EdgeS003G002082P06LogP1 = N3.frac (115378047138020551641) (1185420571065347970264025) := rfl
  have hBridge3 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt4 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge8 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge10 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge9.trans hBridge8
  have hInt11 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1405221930304895697452413429734177895628209200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115378047138020551641 : Int) * (115378047138020551641 : Int) * (1405221930304895697452413429734177895628209200625 : Int) = (13312093761383292407452122929285947792881 : Int) * 1185420571065347970264025 * 1185420571065347970264025 := rfl
  have hBridge15 : (q11EdgeS003G002082P06LogP1 * (q11EdgeS003G002082P06LogY ^ 2)) = N3.frac (13312093761383292407452122929285947792881) (1405221930304895697452413429734177895628209200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1405221930304895697452413429734177895628209200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1405221930304895697452413429734177895628209200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13312093761383292407452122929285947792881 : Int) * 1405221930304895697452413429734177895628209200625 = (13312093761383292407452122929285947792881 : Int) * 1405221930304895697452413429734177895628209200625 := rfl
  have hBridge19 : (q11EdgeS003G002082P06LogP1 * (q11EdgeS003G002082P06LogY ^ 2)) = q11EdgeS003G002082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 1 q11EdgeS003G002082P06LogP1 q11EdgeS003G002082P06LogP2 q11EdgeS003G002082P06LogP1_exact hBridge19
theorem q11EdgeS003G002082P06LogP3_exact : (q11EdgeS003G002082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P06LogP3 := by
  have hBridge1 : q11EdgeS003G002082P06LogP3 = N3.frac (1535923381506630820844590830902280706883161632009962032667721) (1665778983095580062685403308242557015004909775196082721764404415445015625) := rfl
  have hBridge2 : q11EdgeS003G002082P06LogP2 = N3.frac (13312093761383292407452122929285947792881) (1405221930304895697452413429734177895628209200625) := rfl
  have hBridge3 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt4 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge8 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge10 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge9.trans hBridge8
  have hInt11 : (1405221930304895697452413429734177895628209200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1665778983095580062685403308242557015004909775196082721764404415445015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13312093761383292407452122929285947792881 : Int) * (115378047138020551641 : Int) * (1665778983095580062685403308242557015004909775196082721764404415445015625 : Int) = (1535923381506630820844590830902280706883161632009962032667721 : Int) * 1405221930304895697452413429734177895628209200625 * 1185420571065347970264025 := rfl
  have hBridge15 : (q11EdgeS003G002082P06LogP2 * (q11EdgeS003G002082P06LogY ^ 2)) = N3.frac (1535923381506630820844590830902280706883161632009962032667721) (1665778983095580062685403308242557015004909775196082721764404415445015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1665778983095580062685403308242557015004909775196082721764404415445015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1665778983095580062685403308242557015004909775196082721764404415445015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1535923381506630820844590830902280706883161632009962032667721 : Int) * 1665778983095580062685403308242557015004909775196082721764404415445015625 = (1535923381506630820844590830902280706883161632009962032667721 : Int) * 1665778983095580062685403308242557015004909775196082721764404415445015625 := rfl
  have hBridge19 : (q11EdgeS003G002082P06LogP2 * (q11EdgeS003G002082P06LogY ^ 2)) = q11EdgeS003G002082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 2 q11EdgeS003G002082P06LogP2 q11EdgeS003G002082P06LogP3 q11EdgeS003G002082P06LogP2_exact hBridge19
theorem q11EdgeS003G002082P06LogP4_exact : (q11EdgeS003G002082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P06LogP4 := by
  have hBridge1 : q11EdgeS003G002082P06LogP4 = N3.frac (177211840311859974052911064175915463818021979215687498057532652277151515274280161) (1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625) := rfl
  have hBridge2 : q11EdgeS003G002082P06LogP3 = N3.frac (1535923381506630820844590830902280706883161632009962032667721) (1665778983095580062685403308242557015004909775196082721764404415445015625) := rfl
  have hBridge3 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt4 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge8 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge10 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge9.trans hBridge8
  have hInt11 : (1665778983095580062685403308242557015004909775196082721764404415445015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1535923381506630820844590830902280706883161632009962032667721 : Int) * (115378047138020551641 : Int) * (1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625 : Int) = (177211840311859974052911064175915463818021979215687498057532652277151515274280161 : Int) * 1665778983095580062685403308242557015004909775196082721764404415445015625 * 1185420571065347970264025 := rfl
  have hBridge15 : (q11EdgeS003G002082P06LogP3 * (q11EdgeS003G002082P06LogY ^ 2)) = N3.frac (177211840311859974052911064175915463818021979215687498057532652277151515274280161) (1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177211840311859974052911064175915463818021979215687498057532652277151515274280161 : Int) * 1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625 = (177211840311859974052911064175915463818021979215687498057532652277151515274280161 : Int) * 1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625 := rfl
  have hBridge19 : (q11EdgeS003G002082P06LogP3 * (q11EdgeS003G002082P06LogY ^ 2)) = q11EdgeS003G002082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 3 q11EdgeS003G002082P06LogP3 q11EdgeS003G002082P06LogP4 q11EdgeS003G002082P06LogP3_exact hBridge19
theorem q11EdgeS003G002082P06LogP5_exact : (q11EdgeS003G002082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P06LogP5 := by
  have hBridge1 : q11EdgeS003G002082P06LogP5 = N3.frac (20446356064917150700855268342839522251894744747326384897006236061435617178099401265320752240402294201) (2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625) := rfl
  have hBridge2 : q11EdgeS003G002082P06LogP4 = N3.frac (177211840311859974052911064175915463818021979215687498057532652277151515274280161) (1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625) := rfl
  have hBridge3 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt4 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge8 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge10 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge9.trans hBridge8
  have hInt11 : (1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177211840311859974052911064175915463818021979215687498057532652277151515274280161 : Int) * (115378047138020551641 : Int) * (2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625 : Int) = (20446356064917150700855268342839522251894744747326384897006236061435617178099401265320752240402294201 : Int) * 1974648673409817140938514352102955324102624690514993526726086070847276028713637168499901500390625 * 1185420571065347970264025 := rfl
  have hBridge15 : (q11EdgeS003G002082P06LogP4 * (q11EdgeS003G002082P06LogY ^ 2)) = N3.frac (20446356064917150700855268342839522251894744747326384897006236061435617178099401265320752240402294201) (2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20446356064917150700855268342839522251894744747326384897006236061435617178099401265320752240402294201 : Int) * 2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625 = (20446356064917150700855268342839522251894744747326384897006236061435617178099401265320752240402294201 : Int) * 2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625 := rfl
  have hBridge19 : (q11EdgeS003G002082P06LogP4 * (q11EdgeS003G002082P06LogY ^ 2)) = q11EdgeS003G002082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 4 q11EdgeS003G002082P06LogP4 q11EdgeS003G002082P06LogP5 q11EdgeS003G002082P06LogP4_exact hBridge19
theorem q11EdgeS003G002082P06LogP6_exact : (q11EdgeS003G002082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P06LogP6 := by
  have hBridge1 : q11EdgeS003G002082P06LogP6 = N3.frac (2359060633858763407797533237751724419016452472053433988481750466948505196865171139188612328639874826256216740383995333841) (2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625) := rfl
  have hBridge2 : q11EdgeS003G002082P06LogP5 = N3.frac (20446356064917150700855268342839522251894744747326384897006236061435617178099401265320752240402294201) (2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625) := rfl
  have hBridge3 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hInt4 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge8 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge10 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge9.trans hBridge8
  have hInt11 : (2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20446356064917150700855268342839522251894744747326384897006236061435617178099401265320752240402294201 : Int) * (115378047138020551641 : Int) * (2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625 : Int) = (2359060633858763407797533237751724419016452472053433988481750466948505196865171139188612328639874826256216740383995333841 : Int) * 2340789158086897235008802303390143129447308036473763285156169276146836040421332711131526403795945972210543044421884765625 * 1185420571065347970264025 := rfl
  have hBridge15 : (q11EdgeS003G002082P06LogP5 * (q11EdgeS003G002082P06LogY ^ 2)) = N3.frac (2359060633858763407797533237751724419016452472053433988481750466948505196865171139188612328639874826256216740383995333841) (2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2359060633858763407797533237751724419016452472053433988481750466948505196865171139188612328639874826256216740383995333841 : Int) * 2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625 = (2359060633858763407797533237751724419016452472053433988481750466948505196865171139188612328639874826256216740383995333841 : Int) * 2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625 := rfl
  have hBridge19 : (q11EdgeS003G002082P06LogP5 * (q11EdgeS003G002082P06LogY ^ 2)) = q11EdgeS003G002082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06LogY ^ 2) 5 q11EdgeS003G002082P06LogP5 q11EdgeS003G002082P06LogP6 q11EdgeS003G002082P06LogP5_exact hBridge19
def q11EdgeS003G002082P06LogPositive : QI := ⟨((740427904183 : Rat) / 1099511627776), ((740427904185 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P06LogPositive_exact : logPos q11EdgeS003G002082P06LogArgument q11EdgeS003G002082P06LogK = q11EdgeS003G002082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P06LogArgument q11EdgeS003G002082P06LogK q11EdgeS003G002082P06LogDown q11EdgeS003G002082P06LogUp q11EdgeS003G002082P06LogY q11EdgeS003G002082P06LogH0 q11EdgeS003G002082P06LogP6 q11EdgeS003G002082P06LogPositive
    q11EdgeS003G002082P06LogDown_exact q11EdgeS003G002082P06LogUp_exact q11EdgeS003G002082P06LogY_exact q11EdgeS003G002082P06LogH0_exact q11EdgeS003G002082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P06LogDown = N3.frac (539014396517) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082P06LogUp = N3.frac (1078028793035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P06LogY = N3.frac (-10741417371) (1088770210405) := rfl
  have hBridge7 : q11EdgeS003G002082P06LogH0 = N3.frac (180246613179308113368511448696678987961728214633784622373055800192831202066613453566083381959308091016979768281217273004732) (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125) := rfl
  have hBridge8 : q11EdgeS003G002082P06LogP6 = N3.frac (2359060633858763407797533237751724419016452472053433988481750466948505196865171139188612328639874826256216740383995333841) (2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (539014396517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539014396516 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1088770210405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1088770210404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10741417371 : Int) * 1 < (0 : Int) * 1088770210405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10741417370 rfl
  have hBridge16 : q11EdgeS003G002082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082P06LogY) = N3.frac (10741417371) (1088770210405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10741417371) (1088770210405))
  have hInt18 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10741417371 : Int) * (180246613179308113368511448696678987961728214633784622373055800192831202066613453566083381959308091016979768281217273004732 : Int) * (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 : Int) = (-1936104101868137706697766199442882991302807327848150546230616814543582223549132849277029935412139943990635538971422029278277669999572 : Int) * 1088770210405 * 180240765172691087095677777361041020967442718808479772957025034263306375112442618757127533092287839860211814420485126953125 := rfl
  have hBridge22 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0) = N3.frac (-1936104101868137706697766199442882991302807327848150546230616814543582223549132849277029935412139943990635538971422029278277669999572) (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1936104101868137706697766199442882991302807327848150546230616814543582223549132849277029935412139943990635538971422029278277669999572 : Int) * (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 : Int) = (-3872208203736275413395532398885765982605614655696301092461233629087164447098265698554059870824279887981271077942844058556555339999144 : Int) * 1 * 196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) = N3.frac (-3872208203736275413395532398885765982605614655696301092461233629087164447098265698554059870824279887981271077942844058556555339999144) (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3021140942072688874997090447317229900932509803879053599173347995062543030338785317162333691416011779653805303707617897062526884404372168558066452930908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10741417371 : Int) * (2359060633858763407797533237751724419016452472053433988481750466948505196865171139188612328639874826256216740383995333841 : Int) * (3021140942072688874997090447317229900932509803879053599173347995062543030338785317162333691416011779653805303707617897062526884404372168558066452930908203125 : Int) = (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011 : Int) * 1088770210405 * 2774819620522944808239470291881189909412223806681028641909233900778111205415558053309552508628650864408938690214529039626867292186007656494140625 := rfl
  have hBridge32 : ((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) = N3.frac (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011) (3021140942072688874997090447317229900932509803879053599173347995062543030338785317162333691416011779653805303707617897062526884404372168558066452930908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1088770210405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10741417371 : Int) * (-10741417371 : Int) * (1185420571065347970264025 : Int) = (115378047138020551641 : Int) * 1088770210405 * 1088770210405 := rfl
  have hBridge37 : (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) = N3.frac (115378047138020551641) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082P06LogY ^ 2) = (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogY) := pow_two q11EdgeS003G002082P06LogY
  have hBridge39 : (q11EdgeS003G002082P06LogY ^ 2) = N3.frac (115378047138020551641) (1185420571065347970264025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1185420571065347970264025 - (115378047138020551641 : Int) * 1) * (1185420571065347970264025 : Int) = (1185305193018209949712384 : Int) * 1 * 1185420571065347970264025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2)) = N3.frac (1185305193018209949712384) (1185420571065347970264025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3021140942072688874997090447317229900932509803879053599173347995062543030338785317162333691416011779653805303707617897062526884404372168558066452930908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1185420571065347970264025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3020846891715766352079386182671476456669951391769914276119753616836013595276521504048730378800540947384532929061100252305134004655358097169894604800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1185305193018209949712384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011 : Int) * 1185420571065347970264025 * (3020846891715766352079386182671476456669951391769914276119753616836013595276521504048730378800540947384532929061100252305134004655358097169894604800000000000 : Int) = (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011 : Int) * 3021140942072688874997090447317229900932509803879053599173347995062543030338785317162333691416011779653805303707617897062526884404372168558066452930908203125 * (1185305193018209949712384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))) = N3.frac (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011) (3020846891715766352079386182671476456669951391769914276119753616836013595276521504048730378800540947384532929061100252305134004655358097169894604800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3020846891715766352079386182671476456669951391769914276119753616836013595276521504048730378800540947384532929061100252305134004655358097169894604800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011 : Int) * (1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000 : Int) = (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011 : Int) * 1 * 3020846891715766352079386182671476456669951391769914276119753616836013595276521504048730378800540947384532929061100252305134004655358097169894604800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2)))) = N3.frac (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011) (1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G002082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G002082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G002082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1078028793035 : Int) * 549755813888 - (539014396517 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G002082P06LogUp - q11EdgeS003G002082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078028793034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (539014396517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1078028793034 : Int) = (1 : Int) * 1099511627776 * (539014396517 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082P06LogUp - q11EdgeS003G002082P06LogDown) / q11EdgeS003G002082P06LogDown) = N3.frac (1) (1078028793034) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23260521066211400911011273606570368716358625716628339926122102849637304683629215581175223916764165294860903553770471942749531835846257348208188456960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3872208203736275413395532398885765982605614655696301092461233629087164447098265698554059870824279887981271077942844058556555339999144 : Int) * 1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000 - (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011 : Int) * 196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625) * (23260521066211400911011273606570368716358625716628339926122102849637304683629215581175223916764165294860903553770471942749531835846257348208188456960000000000 : Int) = (-458974849233632196664186857144424547188307561089013048371410534775278796414498790082181378383910080716294998990208336731573350967991125977588934422348520899 : Int) * 196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 * 1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) = N3.frac (-458974849233632196664186857144424547188307561089013048371410534775278796414498790082181378383910080716294998990208336731573350967991125977588934422348520899) (23260521066211400911011273606570368716358625716628339926122102849637304683629215581175223916764165294860903553770471942749531835846257348208188456960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23260521066211400911011273606570368716358625716628339926122102849637304683629215581175223916764165294860903553770471942749531835846257348208188456960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-458974849233632196664186857144424547188307561089013048371410534775278796414498790082181378383910080716294998990208336731573350967991125977588934422348520899 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23260521066211400911011273606570368716358625716628339926122102849637304683629215581175223916764165294860903553770471942749531835846257348208188456960000000000) * (1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 : Int) = (764843249324512367884428614184936488384872283111943733688275515285365174263024519185651883715424026124862206103827848537431049626468202248145486831634318748364989609 : Int) * 23260521066211400911011273606570368716358625716628339926122102849637304683629215581175223916764165294860903553770471942749531835846257348208188456960000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) + ((q11EdgeS003G002082P06LogK : Rat) * L2.lo)) = N3.frac (764843249324512367884428614184936488384872283111943733688275515285365174263024519185651883715424026124862206103827848537431049626468202248145486831634318748364989609) (1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3872208203736275413395532398885765982605614655696301092461233629087164447098265698554059870824279887981271077942844058556555339999144 : Int) * 1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000 + (25339654871772792029095580370936245659628205318110647884079688382168035084091324019368419312237112262014133391901644689302661552011 : Int) * 196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625) * (116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000 : Int) = (-2294874246168160983320930383415272482931565324725688117675221091132774993032719802138896038042147453517576012214467599142578404663413277034662519501863594801 : Int) * 196240775820629071057229274023463378048558625611893773300606775577712416202152005557686943798308831687425762974458404814927042822265625 * 1510423445857883176039693091335738228334975695884957138059876808418006797638260752024365189400270473692266464530550126152567002327679048584947302400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) = N3.frac (-2294874246168160983320930383415272482931565324725688117675221091132774993032719802138896038042147453517576012214467599142578404663413277034662519501863594801) (116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1078028793034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2294874246168160983320930383415272482931565324725688117675221091132774993032719802138896038042147453517576012214467599142578404663413277034662519501863594801 : Int) * 1078028793034 + (1 : Int) * 116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000) * (116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000 : Int) = (-2294874246060276475891647897356052018764576838918040937266671747778900551040747151376478964289689768395025426332168444402975648568380882596566852301863594801 : Int) * 116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000 * 1078028793034 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) + ((q11EdgeS003G002082P06LogUp - q11EdgeS003G002082P06LogDown) / q11EdgeS003G002082P06LogDown)) = N3.frac (-2294874246060276475891647897356052018764576838918040937266671747778900551040747151376478964289689768395025426332168444402975648568380882596566852301863594801) (116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2294874246060276475891647897356052018764576838918040937266671747778900551040747151376478964289689768395025426332168444402975648568380882596566852301863594801 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000) * (1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 : Int) = (764843249325565927528428506701510001292411514894755024197769402538105751710899102323177415463939716682404449152682282773067725642487998214992415337387348986988436311 : Int) * 116302605331057004555056368032851843581793128583141699630610514248186523418146077905876119583820826474304517768852359713747659179231286741040942284800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) + ((q11EdgeS003G002082P06LogUp - q11EdgeS003G002082P06LogDown) / q11EdgeS003G002082P06LogDown)) + ((q11EdgeS003G002082P06LogK : Rat) * L2.hi)) = N3.frac (764843249325565927528428506701510001292411514894755024197769402538105751710899102323177415463939716682404449152682282773067725642487998214992415337387348986988436311) (1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (740427904183 : Int) * 1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 ≤ (764843249324512367884428614184936488384872283111943733688275515285365174263024519185651883715424026124862206103827848537431049626468202248145486831634318748364989609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 690340808311323116069282352849079714545947939240653556403912344334933469857868397888874228893754651845637758267267886642723395230979757718149441399624663560915779584 rfl
  have hInt115 : (764843249324512367884428614184936488384872283111943733688275515285365174263024519185651883715424026124862206103827848537431049626468202248145486831634318748364989609 : Int) * 1099511627776 < ((740427904183 : Int)+1) * 1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445426821874780444038689991221739070432500582079089604051268458870013047897464394160697251416995606692492298069180938686843588941200776862328510600375336439084220415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) + ((q11EdgeS003G002082P06LogK : Rat) * L2.lo))) = N3.frac (740427904183) 1099511627776 := root129_rdn_cert (740427904183 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((740427904185 : Int)-1) * 1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 < (764843249325565927528428506701510001292411514894755024197769402538105751710899102323177415463939716682404449152682282773067725642487998214992415337387348986988436311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712974257258644448428094243713268249666895943445754751131340567888765649140674287409757145382989041835667780431243055413020927206065314724081147713040252396514574335 rfl
  have hInt119 : (764843249325565927528428506701510001292411514894755024197769402538105751710899102323177415463939716682404449152682282773067725642487998214992415337387348986988436311 : Int) * 1099511627776 ≤ (740427904185 : Int) * 1135767630186103560107972344070818784978448521319743160455180803204946517755332792049571480310750258538130056336448825329566984172180534580477952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 422793372927459111679878100357550535311552577873988409323840235316180868614658504639814334927761216702462275905205769916546056966115219856396804286959747603485425664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) + ((q11EdgeS003G002082P06LogUp - q11EdgeS003G002082P06LogDown) / q11EdgeS003G002082P06LogDown)) + ((q11EdgeS003G002082P06LogK : Rat) * L2.hi))) = N3.frac (740427904185) 1099511627776 := root129_rup_cert (740427904185 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082P06LogPositive.lo = N3.frac (740427904183) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G002082P06LogPositive.hi = N3.frac (740427904185) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (740427904183 : Int) * 1099511627776 = (740427904183 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) + ((q11EdgeS003G002082P06LogK : Rat) * L2.lo))) = q11EdgeS003G002082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (740427904185 : Int) * 1099511627776 = (740427904185 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082P06LogY * q11EdgeS003G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P06LogY) * q11EdgeS003G002082P06LogP6) / ((1 : Rat) - (q11EdgeS003G002082P06LogY ^ 2))))) + ((q11EdgeS003G002082P06LogUp - q11EdgeS003G002082P06LogDown) / q11EdgeS003G002082P06LogDown)) + ((q11EdgeS003G002082P06LogK : Rat) * L2.hi))) = q11EdgeS003G002082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082P06LogValue : QI := ⟨((740427904183 : Rat) / 1099511627776), ((740427904185 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P06LogValue_exact : logI q11EdgeS003G002082P06LogArgument = q11EdgeS003G002082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P06LogArgument q11EdgeS003G002082P06LogK q11EdgeS003G002082P06LogPositive q11EdgeS003G002082P06LogValue q11EdgeS003G002082P06LogK_exact q11EdgeS003G002082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P06LogArgument = N3.frac (49897589761539164481566433126422485143341281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (49897589761539164481566433126422485143341281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49897589761539164481566433126422485143341280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P06LogPositive.lo = N3.frac (740427904183) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082P06LogPositive.hi = N3.frac (740427904185) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082P06LogValue.lo = N3.frac (740427904183) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082P06LogValue.hi = N3.frac (740427904185) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740427904183 : Int) * 1099511627776 = (740427904183 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082P06LogPositive.lo = q11EdgeS003G002082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (740427904185 : Int) * 1099511627776 = (740427904185 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082P06LogPositive.hi = q11EdgeS003G002082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P06AtanMagnitude : Rat := ((6980931090643325543409 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082P06AtanReduced : Rat := ((1078976769550000000000 : Rat) / 6980931090643325543409)
def q11EdgeS003G002082P06AtanRatio : Rat := ((-2665024012443325543409 : Rat) / 29002701132123302173636)
def q11EdgeS003G002082P06AtanDown : Rat := ((-101032827137 : Rat) / 1099511627776)
def q11EdgeS003G002082P06AtanUp : Rat := ((-394659481 : Rat) / 4294967296)
def q11EdgeS003G002082P06AtanIndex : Nat := 1
theorem q11EdgeS003G002082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P06AtanArgument = q11EdgeS003G002082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P06AtanArgument = N3.frac (6980931090643325543409) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (6980931090643325543409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6980931090643325543409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P06AtanMagnitude = N3.frac (6980931090643325543409) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6980931090643325543409 : Int) * 1078976769550000000000 = (6980931090643325543409 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082P06AtanArgument = q11EdgeS003G002082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P06AtanMagnitude = q11EdgeS003G002082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P06AtanMagnitude = N3.frac (6980931090643325543409) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (6980931090643325543409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5901954321093325543408 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (6980931090643325543409 : Int) = (1078976769550000000000 : Int) * 1 * (6980931090643325543409 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P06AtanMagnitude) = N3.frac (1078976769550000000000) (6980931090643325543409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P06AtanReduced = N3.frac (1078976769550000000000) (6980931090643325543409) := rfl
  have hInt14 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 6980931090643325543409 = (1078976769550000000000 : Int) * 6980931090643325543409 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P06AtanMagnitude) = q11EdgeS003G002082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P06AtanIndex_exact : atIdx q11EdgeS003G002082P06AtanReduced = q11EdgeS003G002082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P06AtanReduced = N3.frac (1078976769550000000000) (6980931090643325543409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6980931090643325543409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6980931090643325543408 rfl
  have hInt12 : (1 : Int) * 6980931090643325543409 ≤ (1078976769550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1650883065756674456591 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G002082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6980931090643325543409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6980931090643325543408 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1078976769550000000000 : Int) * 8 < (3 : Int) * 6980931090643325543409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12310979115529976630226 rfl
  have hBridge25 : q11EdgeS003G002082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G002082P06AtanIndex]
theorem q11EdgeS003G002082P06AtanRatio_exact : (q11EdgeS003G002082P06AtanReduced - (q11EdgeS003G002082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P06AtanReduced * ((q11EdgeS003G002082P06AtanIndex : Rat) / 4)) = q11EdgeS003G002082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P06AtanReduced = N3.frac (1078976769550000000000) (6980931090643325543409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G002082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G002082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G002082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27923724362573302173636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 4 - (1 : Int) * 6980931090643325543409) * (27923724362573302173636 : Int) = (-2665024012443325543409 : Int) * 6980931090643325543409 * 4 := rfl
  have hBridge16 : (q11EdgeS003G002082P06AtanReduced - ((q11EdgeS003G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2665024012443325543409) (27923724362573302173636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (1 : Int) * (6980931090643325543409 : Int) = (269744192387500000000 : Int) * 6980931090643325543409 * 4 := rfl
  have hBridge22 : (q11EdgeS003G002082P06AtanReduced * ((q11EdgeS003G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (269744192387500000000) (6980931090643325543409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6980931090643325543409 + (269744192387500000000 : Int) * 1) * (6980931090643325543409 : Int) = (7250675283030825543409 : Int) * 1 * 6980931090643325543409 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P06AtanReduced * ((q11EdgeS003G002082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7250675283030825543409) (6980931090643325543409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27923724362573302173636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6980931090643325543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29002701132123302173636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7250675283030825543409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2665024012443325543409 : Int) * 6980931090643325543409 * (29002701132123302173636 : Int) = (-2665024012443325543409 : Int) * 27923724362573302173636 * (7250675283030825543409 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P06AtanReduced - ((q11EdgeS003G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P06AtanReduced * ((q11EdgeS003G002082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2665024012443325543409) (29002701132123302173636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P06AtanRatio = N3.frac (-2665024012443325543409) (29002701132123302173636) := rfl
  have hInt35 : (29002701132123302173636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29002701132123302173636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2665024012443325543409 : Int) * 29002701132123302173636 = (-2665024012443325543409 : Int) * 29002701132123302173636 := rfl
  have hBridge38 : ((q11EdgeS003G002082P06AtanReduced - ((q11EdgeS003G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P06AtanReduced * ((q11EdgeS003G002082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P06AtanDown_exact : rdn q11EdgeS003G002082P06AtanRatio = q11EdgeS003G002082P06AtanDown := by
  have hBridge1 : q11EdgeS003G002082P06AtanRatio = N3.frac (-2665024012443325543409) (29002701132123302173636) := rfl
  have hInt2 : 0 < (29002701132123302173636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-101032827137 : Int) * 29002701132123302173636 ≤ (-2665024012443325543409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4200039098273008631748 rfl
  have hInt4 : (-2665024012443325543409 : Int) * 1099511627776 < ((-101032827137 : Int)+1) * 29002701132123302173636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24802662033850293541887 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P06AtanRatio) = N3.frac (-101032827137) 1099511627776 := root129_rdn_cert (-101032827137 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101032827137 : Int) * 1099511627776 = (-101032827137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P06AtanRatio) = q11EdgeS003G002082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P06AtanUp_exact : rup q11EdgeS003G002082P06AtanRatio = q11EdgeS003G002082P06AtanUp := by
  have hBridge1 : q11EdgeS003G002082P06AtanRatio = N3.frac (-2665024012443325543409) (29002701132123302173636) := rfl
  have hInt2 : 0 < (29002701132123302173636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-101032827136 : Int)-1) * 29002701132123302173636 < (-2665024012443325543409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4200039098273008631747 rfl
  have hInt4 : (-2665024012443325543409 : Int) * 1099511627776 ≤ (-101032827136 : Int) * 29002701132123302173636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24802662033850293541888 rfl
  have hBridge5 : (rup q11EdgeS003G002082P06AtanRatio) = N3.frac (-101032827136) 1099511627776 := root129_rup_cert (-101032827136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P06AtanUp = N3.frac (-394659481) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101032827136 : Int) * 4294967296 = (-394659481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P06AtanRatio) = q11EdgeS003G002082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P06AtanH0 : Rat := ((811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G002082P06AtanH1 : Rat := ((223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G002082P06AtanH2 : Rat := ((110644412196317564330337996781157997566130966065419910874789763136631683183 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G002082P06AtanH3 : Rat := ((13067729602958521401837408984033454289802929352989 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G002082P06AtanH4 : Rat := ((1200574120575206055383365 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G002082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P06AtanP1 : Rat := ((10207632159294923616769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G002082P06AtanP2 : Rat := ((104195754299471944871046652088270107977999361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G002082P06AtanP3 : Rat := ((1063591932449282129893945261773726118819030188710512132026890884609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G002082P06AtanP4 : Rat := ((10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G002082P06AtanP5 : Rat := ((110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G002082P06AtanP6 : Rat := ((1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G002082P06AtanH6_exact : hsum (-q11EdgeS003G002082P06AtanDown ^ 2) 6 0 = q11EdgeS003G002082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge8 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (-10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P06AtanH5_exact : hsum (-q11EdgeS003G002082P06AtanDown ^ 2) 5 1 = q11EdgeS003G002082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge8 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (-10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10207632159294923616769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH6)) = q11EdgeS003G002082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P06AtanDown ^ 2) 5 0 q11EdgeS003G002082P06AtanH6 q11EdgeS003G002082P06AtanH5 q11EdgeS003G002082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c5007102219351d3 : q11EdgeS003G002082P06AtanH4 = N3.frac (1200574120575206055383365) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanH4_exact : hsum (-q11EdgeS003G002082P06AtanDown ^ 2) 4 2 = q11EdgeS003G002082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge8 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (-10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P06AtanH4 = N3.frac (1200574120575206055383365) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c5007102219351d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10207632159294923616769 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-927966559935902146979 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH5) = N3.frac (-927966559935902146979) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-927966559935902146979 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200574120575206055383365 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH5)) = N3.frac (1200574120575206055383365) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200574120575206055383365 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200574120575206055383365 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH5)) = q11EdgeS003G002082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P06AtanDown ^ 2) 4 1 q11EdgeS003G002082P06AtanH5 q11EdgeS003G002082P06AtanH4 q11EdgeS003G002082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7d32c8086ea6c3e : q11EdgeS003G002082P06AtanH3 = N3.frac (13067729602958521401837408984033454289802929352989) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanH3_exact : hsum (-q11EdgeS003G002082P06AtanDown ^ 2) 3 3 = q11EdgeS003G002082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge8 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (-10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P06AtanH3 = N3.frac (13067729602958521401837408984033454289802929352989) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7d32c8086ea6c3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P06AtanH4 = N3.frac (1200574120575206055383365) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c5007102219351d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10207632159294923616769 : Int) * (1200574120575206055383365 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-12255019002800694570822072916156126728637647685 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH4) = N3.frac (-12255019002800694570822072916156126728637647685) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-12255019002800694570822072916156126728637647685 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13067729602958521401837408984033454289802929352989 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH4)) = N3.frac (13067729602958521401837408984033454289802929352989) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13067729602958521401837408984033454289802929352989 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13067729602958521401837408984033454289802929352989 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH4)) = q11EdgeS003G002082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P06AtanDown ^ 2) 3 2 q11EdgeS003G002082P06AtanH4 q11EdgeS003G002082P06AtanH3 q11EdgeS003G002082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0e9ae6ed2fb610e : q11EdgeS003G002082P06AtanH2 = N3.frac (110644412196317564330337996781157997566130966065419910874789763136631683183) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanH2_exact : hsum (-q11EdgeS003G002082P06AtanDown ^ 2) 2 4 = q11EdgeS003G002082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge8 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (-10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P06AtanH2 = N3.frac (110644412196317564330337996781157997566130966065419910874789763136631683183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0e9ae6ed2fb610e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P06AtanH3 = N3.frac (13067729602958521401837408984033454289802929352989) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7d32c8086ea6c3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-10207632159294923616769 : Int) * (13067729602958521401837408984033454289802929352989 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-133390576944129686681949153129173786200103887548816697374285508960672541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH3) = N3.frac (-133390576944129686681949153129173786200103887548816697374285508960672541) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-133390576944129686681949153129173786200103887548816697374285508960672541 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110644412196317564330337996781157997566130966065419910874789763136631683183 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH3)) = N3.frac (110644412196317564330337996781157997566130966065419910874789763136631683183) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110644412196317564330337996781157997566130966065419910874789763136631683183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110644412196317564330337996781157997566130966065419910874789763136631683183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH3)) = q11EdgeS003G002082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P06AtanDown ^ 2) 2 3 q11EdgeS003G002082P06AtanH3 q11EdgeS003G002082P06AtanH2 q11EdgeS003G002082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cafe7d8cfa97527d : q11EdgeS003G002082P06AtanH1 = N3.frac (223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanH1_exact : hsum (-q11EdgeS003G002082P06AtanDown ^ 2) 1 5 = q11EdgeS003G002082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge8 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (-10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P06AtanH1 = N3.frac (223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cafe7d8cfa97527d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P06AtanH2 = N3.frac (110644412196317564330337996781157997566130966065419910874789763136631683183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0e9ae6ed2fb610e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10207632159294923616769 : Int) * (110644412196317564330337996781157997566130966065419910874789763136631683183 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1129417460181414641255127466218570968699007575249351023854359454135372911843842528013566514095727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH2) = N3.frac (-1129417460181414641255127466218570968699007575249351023854359454135372911843842528013566514095727) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1129417460181414641255127466218570968699007575249351023854359454135372911843842528013566514095727 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH2)) = N3.frac (223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH2)) = q11EdgeS003G002082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P06AtanDown ^ 2) 1 4 q11EdgeS003G002082P06AtanH2 q11EdgeS003G002082P06AtanH1 q11EdgeS003G002082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f797f1f54911399 : q11EdgeS003G002082P06AtanH0 = N3.frac (811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanH0_exact : hsum (-q11EdgeS003G002082P06AtanDown ^ 2) 0 6 = q11EdgeS003G002082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge8 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (-10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P06AtanH0 = N3.frac (811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f797f1f54911399
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P06AtanH1 = N3.frac (223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cafe7d8cfa97527d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10207632159294923616769 : Int) * (223149221311514144010222151681584401064584967272199189820585009367197698295123415224397452614244753 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2277825167781031908810478625214310695060705534729963009172173462976401963998078935289919501476042016673555083724141063057 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH1) = N3.frac (-2277825167781031908810478625214310695060705534729963009172173462976401963998078935289919501476042016673555083724141063057) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2277825167781031908810478625214310695060705534729963009172173462976401963998078935289919501476042016673555083724141063057 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH1)) = N3.frac (811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P06AtanDown ^ 2)) * q11EdgeS003G002082P06AtanH1)) = q11EdgeS003G002082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P06AtanDown ^ 2) 0 5 q11EdgeS003G002082P06AtanH1 q11EdgeS003G002082P06AtanH0 q11EdgeS003G002082P06AtanH1_exact hBridge33
theorem q11EdgeS003G002082P06AtanP0_exact : (q11EdgeS003G002082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_579a5784f711407f : q11EdgeS003G002082P06AtanP1 = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanP1_exact : (q11EdgeS003G002082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P06AtanP1 = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_579a5784f711407f
  have hBridge2 : q11EdgeS003G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge10 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10207632159294923616769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P06AtanP0 * (q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10207632159294923616769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10207632159294923616769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P06AtanP0 * (q11EdgeS003G002082P06AtanDown ^ 2)) = q11EdgeS003G002082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06AtanDown ^ 2) 0 q11EdgeS003G002082P06AtanP0 q11EdgeS003G002082P06AtanP1 q11EdgeS003G002082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a7ebc6f40c3413c : q11EdgeS003G002082P06AtanP2 = N3.frac (104195754299471944871046652088270107977999361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanP2_exact : (q11EdgeS003G002082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P06AtanP2 = N3.frac (104195754299471944871046652088270107977999361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a7ebc6f40c3413c
  have hBridge2 : q11EdgeS003G002082P06AtanP1 = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_579a5784f711407f
  have hBridge3 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge10 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10207632159294923616769 : Int) * (10207632159294923616769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (104195754299471944871046652088270107977999361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P06AtanP1 * (q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (104195754299471944871046652088270107977999361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104195754299471944871046652088270107977999361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (104195754299471944871046652088270107977999361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P06AtanP1 * (q11EdgeS003G002082P06AtanDown ^ 2)) = q11EdgeS003G002082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06AtanDown ^ 2) 1 q11EdgeS003G002082P06AtanP1 q11EdgeS003G002082P06AtanP2 q11EdgeS003G002082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1774d30444769a65 : q11EdgeS003G002082P06AtanP3 = N3.frac (1063591932449282129893945261773726118819030188710512132026890884609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanP3_exact : (q11EdgeS003G002082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P06AtanP3 = N3.frac (1063591932449282129893945261773726118819030188710512132026890884609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1774d30444769a65
  have hBridge2 : q11EdgeS003G002082P06AtanP2 = N3.frac (104195754299471944871046652088270107977999361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a7ebc6f40c3413c
  have hBridge3 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge10 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104195754299471944871046652088270107977999361 : Int) * (10207632159294923616769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1063591932449282129893945261773726118819030188710512132026890884609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P06AtanP2 * (q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (1063591932449282129893945261773726118819030188710512132026890884609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1063591932449282129893945261773726118819030188710512132026890884609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1063591932449282129893945261773726118819030188710512132026890884609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P06AtanP2 * (q11EdgeS003G002082P06AtanDown ^ 2)) = q11EdgeS003G002082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06AtanDown ^ 2) 2 q11EdgeS003G002082P06AtanP2 q11EdgeS003G002082P06AtanP3 q11EdgeS003G002082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1cb9060bbec4d9e3 : q11EdgeS003G002082P06AtanP4 = N3.frac (10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanP4_exact : (q11EdgeS003G002082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P06AtanP4 = N3.frac (10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1cb9060bbec4d9e3
  have hBridge2 : q11EdgeS003G002082P06AtanP3 = N3.frac (1063591932449282129893945261773726118819030188710512132026890884609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1774d30444769a65
  have hBridge3 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge10 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1063591932449282129893945261773726118819030188710512132026890884609 : Int) * (10207632159294923616769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P06AtanP3 * (q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P06AtanP3 * (q11EdgeS003G002082P06AtanDown ^ 2)) = q11EdgeS003G002082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06AtanDown ^ 2) 3 q11EdgeS003G002082P06AtanP3 q11EdgeS003G002082P06AtanP4 q11EdgeS003G002082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_78ce26aca18d2124 : q11EdgeS003G002082P06AtanP5 = N3.frac (110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanP5_exact : (q11EdgeS003G002082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P06AtanP5 = N3.frac (110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78ce26aca18d2124
  have hBridge2 : q11EdgeS003G002082P06AtanP4 = N3.frac (10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1cb9060bbec4d9e3
  have hBridge3 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge10 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10856755214035926285053723131873162102712205442533011798476846076826410439286004116408321 : Int) * (10207632159294923616769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P06AtanP4 * (q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P06AtanP4 * (q11EdgeS003G002082P06AtanDown ^ 2)) = q11EdgeS003G002082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06AtanDown ^ 2) 4 q11EdgeS003G002082P06AtanP4 q11EdgeS003G002082P06AtanP5 q11EdgeS003G002082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a15cb0271c15b75 : q11EdgeS003G002082P06AtanP6 = N3.frac (1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanP6_exact : (q11EdgeS003G002082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P06AtanP6 = N3.frac (1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a15cb0271c15b75
  have hBridge2 : q11EdgeS003G002082P06AtanP5 = N3.frac (110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78ce26aca18d2124
  have hBridge3 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101032827137 : Int) * (-101032827137 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10207632159294923616769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P06AtanDown ^ 2) = (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanDown) := pow_two q11EdgeS003G002082P06AtanDown
  have hBridge10 : (q11EdgeS003G002082P06AtanDown ^ 2) = N3.frac (10207632159294923616769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110821763668385962842766959377081805482186360306111306346691083254991592670870886021389843434808003127326734849 : Int) * (10207632159294923616769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P06AtanP5 * (q11EdgeS003G002082P06AtanDown ^ 2)) = N3.frac (1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P06AtanP5 * (q11EdgeS003G002082P06AtanDown ^ 2)) = q11EdgeS003G002082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P06AtanDown ^ 2) 5 q11EdgeS003G002082P06AtanP5 q11EdgeS003G002082P06AtanP6 q11EdgeS003G002082P06AtanP5_exact hBridge19
def q11EdgeS003G002082P06AtanSeries : QI := ⟨((-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203 : Rat) / (4095 * 2 ^ 520)), ((-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G002082P06AtanShifted : QI := ⟨((205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309 : Rat) / (390529632568359375 * 2 ^ 520)), ((205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G002082P06AtanPositive : QI := ⟨((1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557 : Rat) / (390529632568359375 * 2 ^ 520)), ((1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G002082P06AtanValue : QI := ⟨((779250918929 : Rat) / 549755813888), ((389625459465 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_607b68b091620bfa : q11EdgeS003G002082P06AtanSeries.lo = N3.frac (-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2d0c386ca86fb41 : q11EdgeS003G002082P06AtanSeries.hi = N3.frac (-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanSeries_exact : atser q11EdgeS003G002082P06AtanRatio = q11EdgeS003G002082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P06AtanRatio q11EdgeS003G002082P06AtanDown q11EdgeS003G002082P06AtanUp q11EdgeS003G002082P06AtanH0 q11EdgeS003G002082P06AtanP6 q11EdgeS003G002082P06AtanSeries
    q11EdgeS003G002082P06AtanDown_exact q11EdgeS003G002082P06AtanUp_exact q11EdgeS003G002082P06AtanH0_exact q11EdgeS003G002082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P06AtanDown = N3.frac (-101032827137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P06AtanUp = N3.frac (-394659481) (4294967296) := rfl
  have hBridge6 : q11EdgeS003G002082P06AtanH0 = N3.frac (811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f797f1f54911399
  have hBridge7 : q11EdgeS003G002082P06AtanP6 = N3.frac (1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a15cb0271c15b75
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-101032827137 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101032827136 rfl
  have hBridge11 : q11EdgeS003G002082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-101032827137 : Int) * (811130886429595173832804060555734429718796619206475443532485523847327598971306897373048366781767374885635944087691319350383 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-81950846634122868318739158390119196791858454347947847597453014574821940486277308785266995043802476190166731483325514237342708773743471 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanH0) = N3.frac (-81950846634122868318739158390119196791858454347947847597453014574821940486277308785266995043802476190166731483325514237342708773743471) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G002082P06AtanDown) = N3.frac (101032827137) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-101032827137) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (101032827137 : Int) * (1131227798771198321295806824386366121744649858453413788281143229113848057110934972271943402059573050034989176494536272451054553082881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (114291142645819501009823836731172644477820306003715273438941060223797396446972396685999145895332533740208913270438466839523729954979506506941697 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G002082P06AtanDown) * q11EdgeS003G002082P06AtanP6) = N3.frac (114291142645819501009823836731172644477820306003715273438941060223797396446972396685999145895332533740208913270438466839523729954979506506941697) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (114291142645819501009823836731172644477820306003715273438941060223797396446972396685999145895332533740208913270438466839523729954979506506941697 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (114291142645819501009823836731172644477820306003715273438941060223797396446972396685999145895332533740208913270438466839523729954979506506941697 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G002082P06AtanDown) * q11EdgeS003G002082P06AtanP6) / (13 : Rat)) = N3.frac (114291142645819501009823836731172644477820306003715273438941060223797396446972396685999145895332533740208913270438466839523729954979506506941697) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-81950846634122868318739158390119196791858454347947847597453014574821940486277308785266995043802476190166731483325514237342708773743471 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (114291142645819501009823836731172644477820306003715273438941060223797396446972396685999145895332533740208913270438466839523729954979506506941697 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanH0) - (((-q11EdgeS003G002082P06AtanDown) * q11EdgeS003G002082P06AtanP6) / (13 : Rat))) = N3.frac (-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-81950846634122868318739158390119196791858454347947847597453014574821940486277308785266995043802476190166731483325514237342708773743471 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (114291142645819501009823836731172644477820306003715273438941060223797396446972396685999145895332533740208913270438466839523729954979506506941697 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1287942427658470919396901556156499322759450171340974933990387003434097949925928959497715676836112449946300571392891134810267227216934473972351871790640617265093 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanH0) + (((-q11EdgeS003G002082P06AtanDown) * q11EdgeS003G002082P06AtanP6) / (13 : Rat))) = N3.frac (-1287942427658470919396901556156499322759450171340974933990387003434097949925928959497715676836112449946300571392891134810267227216934473972351871790640617265093) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-394659481 : Int) * 1099511627776 - (-101032827137 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G002082P06AtanUp - q11EdgeS003G002082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1287942427658470919396901556156499322759450171340974933990387003434097949925928959497715676836112449946300571392891134810267227216934473972351871790640617265093 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanH0) + (((-q11EdgeS003G002082P06AtanDown) * q11EdgeS003G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P06AtanUp - q11EdgeS003G002082P06AtanDown)) = N3.frac (-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G002082P06AtanSeries.lo = N3.frac (-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_607b68b091620bfa
  have hBridge53 : q11EdgeS003G002082P06AtanSeries.hi = N3.frac (-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2d0c386ca86fb41
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanH0) - (((-q11EdgeS003G002082P06AtanDown) * q11EdgeS003G002082P06AtanP6) / (13 : Rat))) = q11EdgeS003G002082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G002082P06AtanDown * q11EdgeS003G002082P06AtanH0) + (((-q11EdgeS003G002082P06AtanDown) * q11EdgeS003G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P06AtanUp - q11EdgeS003G002082P06AtanDown)) = q11EdgeS003G002082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_807761bb706b4e61 : q11EdgeS003G002082P06AtanShifted.lo = N3.frac (205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91362df2f0b90d2c : q11EdgeS003G002082P06AtanShifted.hi = N3.frac (205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanShifted_exact : atanS q11EdgeS003G002082P06AtanReduced = q11EdgeS003G002082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P06AtanReduced q11EdgeS003G002082P06AtanRatio q11EdgeS003G002082P06AtanIndex q11EdgeS003G002082P06AtanSeries q11EdgeS003G002082P06AtanShifted
    q11EdgeS003G002082P06AtanIndex_exact q11EdgeS003G002082P06AtanRatio_exact q11EdgeS003G002082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G002082P06AtanSeries.lo = N3.frac (-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_607b68b091620bfa
  have hBridge9 : q11EdgeS003G002082P06AtanSeries.hi = N3.frac (-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2d0c386ca86fb41
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1287942427658542922816768422442135511776590810106995960783169344056364482793869951857477269446024629408214630889147466425627603451043373922223508879739990534203 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G002082P06AtanSeries.lo) = N3.frac (205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1287942427645687359083357567968991682103447155318934424596173946571329702176263062227248736621719796454255571770991643527325067096177614511945186262311358994373 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G002082P06AtanSeries.hi) = N3.frac (205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G002082P06AtanShifted.lo = N3.frac (205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_807761bb706b4e61
  have hBridge21 : q11EdgeS003G002082P06AtanShifted.hi = N3.frac (205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91362df2f0b90d2c
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G002082P06AtanSeries.lo) = q11EdgeS003G002082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G002082P06AtanSeries.hi) = q11EdgeS003G002082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G002082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fd7b12d307539b31 : q11EdgeS003G002082P06AtanPositive.lo = N3.frac (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05d314b44350ed2c : q11EdgeS003G002082P06AtanPositive.hi = N3.frac (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P06AtanPositive_exact : atanP q11EdgeS003G002082P06AtanMagnitude = q11EdgeS003G002082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P06AtanMagnitude q11EdgeS003G002082P06AtanReduced q11EdgeS003G002082P06AtanShifted q11EdgeS003G002082P06AtanPositive
    q11EdgeS003G002082P06AtanReduced_exact q11EdgeS003G002082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P06AtanMagnitude = N3.frac (6980931090643325543409) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (6980931090643325543409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5901954321093325543408 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082P06AtanShifted.lo = N3.frac (205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_807761bb706b4e61
  have hBridge24 : q11EdgeS003G002082P06AtanShifted.hi = N3.frac (205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91362df2f0b90d2c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (205554733702848389279728602702723292601772004606349526681529683750056483666672370481816363500570246553843910724474871883111780376184718807905512759117822428114753539419293003 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P06AtanShifted.hi) = N3.frac (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (205554733701622387181499938219521438233944156309201790951195045627581659117085386086255781133596537973121012160454287843334542984711532932590768080783827448614699118390000309 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P06AtanShifted.lo) = N3.frac (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P06AtanPositive.lo = N3.frac (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd7b12d307539b31
  have hBridge46 : q11EdgeS003G002082P06AtanPositive.hi = N3.frac (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05d314b44350ed2c
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P06AtanShifted.hi) = q11EdgeS003G002082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P06AtanShifted.lo) = q11EdgeS003G002082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P06AtanValue_exact : atanI q11EdgeS003G002082P06AtanArgument = q11EdgeS003G002082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P06AtanArgument q11EdgeS003G002082P06AtanMagnitude q11EdgeS003G002082P06AtanPositive q11EdgeS003G002082P06AtanValue
    q11EdgeS003G002082P06AtanMagnitude_exact q11EdgeS003G002082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P06AtanArgument = N3.frac (6980931090643325543409) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (6980931090643325543409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6980931090643325543409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P06AtanPositive.lo = N3.frac (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd7b12d307539b31
  have hBridge10 : q11EdgeS003G002082P06AtanPositive.hi = N3.frac (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05d314b44350ed2c
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1558501837858 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1280273005691421243561059207235254897271203469386025376872707876519160442222600198968342425600966146941202620552816109656107443471877064705252703858153994770268836105899999232 rfl
  have hInt13 : (1900024627975378604354177636194131112573630978478371069490086891401999621259209597937147813563055876308581255275329954881454511938336380774558466511665354312202057345321253557 : Int) * 1099511627776 < ((1558501837858 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60180448242048852209341973615646955561511448468609654420699938716206347405114031256356677206491605412085476597419739422167023083663003750085328189695477229731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P06AtanPositive.lo) = N3.frac (1558501837858) 1099511627776 := root129_rdn_cert (1558501837858 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1558501837860 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1287823121807362275440242405780108046568623487172868368596038296399222521799003312217325758962189933349293052159826928926594947552078433657658674408017057783028829858494939135 rfl
  have hInt17 : (1900024627976604606459108567947000317420310832679773314484585104113747620965263621408885229878168156040427649353387827682998189815560745895264583522777049633978801926589793611 : Int) * 1099511627776 ≤ (1558501837860 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52630332126107820330158775070793806264091430681766662697369518836144267828710918007373343845267819003995044990408920151679519003461634797679357639832414216971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS003G002082P06AtanPositive.hi) = N3.frac (1558501837860) 1099511627776 := root129_rup_cert (1558501837860 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P06AtanValue.lo = N3.frac (779250918929) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G002082P06AtanValue.hi = N3.frac (389625459465) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1558501837858 : Int) * 549755813888 = (779250918929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P06AtanPositive.lo) = q11EdgeS003G002082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1558501837860 : Int) * 274877906944 = (389625459465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P06AtanPositive.hi) = q11EdgeS003G002082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P06 : EV := ⟨⟨((-168978943131 : Rat) / 274877906944), ((-675915772521 : Rat) / 1099511627776)⟩, ⟨((740427904183 : Rat) / 2199023255552), ((740427904185 : Rat) / 2199023255552)⟩, ⟨((779250918929 : Rat) / 549755813888), ((389625459465 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G002082P06AtU_exact : edge q11EdgeS003G002082P06U q11EdgeS003G002082Y = q11EdgeS003G002082P06 := by
  refine q11Edge082_exact q11EdgeS003G002082P06U q11EdgeS003G002082Y q11EdgeS003G002082P06LogArgument q11EdgeS003G002082P06AtanArgument q11EdgeS003G002082P06LogValue q11EdgeS003G002082P06AtanValue q11EdgeS003G002082P06
    q11EdgeS003G002082P06LogArgument_exact q11EdgeS003G002082P06AtanArgument_exact q11EdgeS003G002082P06LogValue_exact q11EdgeS003G002082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P06U = N3.frac (6980931090643325543409) (5044400025523104205000) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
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
  have hInt17 : 0 < (5044400025523104205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5044400025523104204999 rfl
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (6980931090643325543409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6980931090643325543409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P06LogValue.lo = N3.frac (740427904183) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082P06LogValue.hi = N3.frac (740427904185) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (740427904183 : Int) * (2199023255552 : Int) = (740427904183 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.lo) = N3.frac (740427904183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (740427904185 : Int) * (2199023255552 : Int) = (740427904185 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.hi) = N3.frac (740427904185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P06AtanValue.lo = N3.frac (779250918929) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G002082P06AtanValue.hi = N3.frac (389625459465) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((740427904183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1458595351369 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1458595351369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6980931090643325543409 : Int) * (-1458595351369 : Int) * (11092752966432408500672040796160000 : Int) = (-10182353637039677809243303217076921 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10182353637039677809243303217076921) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (779250918929 : Int) * (4333106627512659570575015936 : Int) = (1313740061210752134081171875 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P06AtanValue.lo) = N3.frac (1313740061210752134081171875) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10182353637039677809243303217076921 : Int) * 4333106627512659570575015936 + (1313740061210752134081171875 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (-6819179080340152345995503217076921 : Int) * 11092752966432408500672040796160000 * 4333106627512659570575015936 := rfl
  have hBridge57 : ((q11EdgeS003G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P06AtanValue.lo)) = N3.frac (-6819179080340152345995503217076921) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((740427904185 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1458595351367 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1458595351367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6980931090643325543409 : Int) * (-1458595351367 : Int) * (11092752966432408500672040796160000 : Int) = (-10182353637025715947062016565990103 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10182353637025715947062016565990103) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (389625459465 : Int) * (2166553313756329785287507968 : Int) = (656870030606219017641796875 : Int) * 1008880005104620841 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P06AtanValue.hi) = N3.frac (656870030606219017641796875) (2166553313756329785287507968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10182353637025715947062016565990103 : Int) * 2166553313756329785287507968 + (656870030606219017641796875 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (-6819179080321874576736016565990103 : Int) * 11092752966432408500672040796160000 * 2166553313756329785287507968 := rfl
  have hBridge77 : ((q11EdgeS003G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P06AtanValue.hi)) = N3.frac (-6819179080321874576736016565990103) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-675915772524 : Int) * 11092752966432408500672040796160000 ≤ (-6819179080340152345995503217076921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3206446244346130519640323395682304 rfl
  have hInt80 : (-6819179080340152345995503217076921 : Int) * 1099511627776 < ((-675915772524 : Int)+1) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7886306722086277981031717400477695 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P06AtanValue.lo))) = N3.frac (-675915772524) 1099511627776 := root129_rdn_cert (-675915772524 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-675915772521 : Int)-1) * 11092752966432408500672040796160000 < (-6819179080321874576736016565990103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1117560142093615384906460479619071 rfl
  have hInt84 : (-6819179080321874576736016565990103 : Int) * 1099511627776 ≤ (-675915772521 : Int) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9975192824338793115765580316540928 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P06AtanValue.hi))) = N3.frac (-675915772521) 1099511627776 := root129_rup_cert (-675915772521 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P06.g.lo = N3.frac (-168978943131) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-675915772524 : Int) * 274877906944 = (-168978943131 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P06AtanValue.lo))) = q11EdgeS003G002082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P06.g.hi = N3.frac (-675915772521) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-675915772521 : Int) * 1099511627776 = (-675915772521 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P06AtanValue.hi))) = q11EdgeS003G002082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P06.l.lo = N3.frac (740427904183) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (740427904183 : Int) * 2199023255552 = (740427904183 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.lo) = q11EdgeS003G002082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P06.l.hi = N3.frac (740427904185) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (740427904185 : Int) * 2199023255552 = (740427904185 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P06LogValue.hi) = q11EdgeS003G002082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P06.a.lo = N3.frac (779250918929) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (779250918929 : Int) * 549755813888 = (779250918929 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G002082P06AtanValue.lo = q11EdgeS003G002082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P06.a.hi = N3.frac (389625459465) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (389625459465 : Int) * 274877906944 = (389625459465 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G002082P06AtanValue.hi = q11EdgeS003G002082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P06_exact : edge (q11EdgeS003G002082X - pinnedEdge 6) q11EdgeS003G002082Y = q11EdgeS003G002082P06 := by
  rw [q11EdgeS003G002082P06U_exact]
  exact q11EdgeS003G002082P06AtU_exact

end Li2Lean.P0.Q11Data
end
