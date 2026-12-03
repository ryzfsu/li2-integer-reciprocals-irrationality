/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082F04U : Rat := ((8634766806243223274981 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082F04LogArgument : Rat := ((74561860365622459331769880722864483140550361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082F04AtanArgument : Rat := ((8634766806243223274981 : Rat) / 51600071925000000000)
theorem q11EdgeS000G023082F04U_exact : q11EdgeS000G023082X + frequencyEdge 4 = q11EdgeS000G023082F04U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 2 + (9 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (8634766806243223274981 : Int) * 1250406181029753845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G023082X + frequencyEdge 4) = N3.frac (8634766806243223274981) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082F04U = N3.frac (8634766806243223274981) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8634766806243223274981 : Int) * 1250406181029753845000 = (8634766806243223274981 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X + frequencyEdge 4) = q11EdgeS000G023082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082F04LogArgument_exact : q11EdgeS000G023082F04U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082F04LogArgument := by
  have hBridge1 : q11EdgeS000G023082F04U = N3.frac (8634766806243223274981) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8634766806243223274981 : Int) * (8634766806243223274981 : Int) * (1563515617557413544393917181292284025000000 : Int) = (74559197798199794158564255722864483140550361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082F04U * q11EdgeS000G023082F04U) = N3.frac (74559197798199794158564255722864483140550361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04U ^ 2) = (q11EdgeS000G023082F04U * q11EdgeS000G023082F04U) := pow_two q11EdgeS000G023082F04U
  have hBridge8 : (q11EdgeS000G023082F04U ^ 2) = N3.frac (74559197798199794158564255722864483140550361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74559197798199794158564255722864483140550361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (74561860365622459331769880722864483140550361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082F04U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (74561860365622459331769880722864483140550361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082F04LogArgument = N3.frac (74561860365622459331769880722864483140550361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74561860365622459331769880722864483140550361 : Int) * 1563515617557413544393917181292284025000000 = (74561860365622459331769880722864483140550361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082F04U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082F04AtanArgument_exact : q11EdgeS000G023082F04U / q11EdgeS000G023082Y = q11EdgeS000G023082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G023082F04U = N3.frac (8634766806243223274981) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8634766806243223274981 : Int) * 250081236205950769 * (51600071925000000000 : Int) = (8634766806243223274981 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082F04U / q11EdgeS000G023082Y) = N3.frac (8634766806243223274981) (51600071925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082F04AtanArgument = N3.frac (8634766806243223274981) (51600071925000000000) := rfl
  have hInt10 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8634766806243223274981 : Int) * 51600071925000000000 = (8634766806243223274981 : Int) * 51600071925000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082F04U / q11EdgeS000G023082Y) = q11EdgeS000G023082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082F04LogK : Int := 6
def q11EdgeS000G023082F04LogDown : Rat := ((409641897021 : Rat) / 549755813888)
def q11EdgeS000G023082F04LogUp : Rat := ((819283794043 : Rat) / 1099511627776)
def q11EdgeS000G023082F04LogY : Rat := ((-140113916867 : Rat) / 959397710909)
theorem q11EdgeS000G023082F04LogK_exact : logRed q11EdgeS000G023082F04LogArgument = q11EdgeS000G023082F04LogK := by
  have hBridge1 : q11EdgeS000G023082F04LogArgument = N3.frac (74561860365622459331769880722864483140550361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-553053129746936259929498886581029526516759 : Int) * 74561860365622459331769880722864483140550361 + (26374325764256268299071466653795833413802342 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082F04LogArgument.num = (74561860365622459331769880722864483140550361 : Int) ∧ q11EdgeS000G023082F04LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (-553053129746936259929498886581029526516759) (26374325764256268299071466653795833413802342) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74561860365622459331769880722864483140550361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74561860365622459331769880722864483140550361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74561860365622459331769880722864483140550361 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50032499761837233420605349801353088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74561860365622459331769880722864483140550361 : Int) * 1 * (50032499761837233420605349801353088800000000 : Int) = (74561860365622459331769880722864483140550361 : Int) * 1563515617557413544393917181292284025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082F04LogArgument / pow2z (5 : Int)) = N3.frac (74561860365622459331769880722864483140550361) (50032499761837233420605349801353088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50032499761837233420605349801353088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50032499761837233420605349801353088799999999 rfl
  have hInt41 : (4 : Int) * 50032499761837233420605349801353088800000000 < (74561860365622459331769880722864483140550361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23555582049518444312888242963181094221651082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G023082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G023082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74561860365622459331769880722864483140550361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G023082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G023082F04LogDown_exact : rdn (q11EdgeS000G023082F04LogArgument / pow2z q11EdgeS000G023082F04LogK) = q11EdgeS000G023082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogArgument = N3.frac (74561860365622459331769880722864483140550361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100064999523674466841210699602706177600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74561860365622459331769880722864483140550361 : Int) * 1 * (100064999523674466841210699602706177600000000 : Int) = (74561860365622459331769880722864483140550361 : Int) * 1563515617557413544393917181292284025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F04LogArgument / pow2z q11EdgeS000G023082F04LogK) = N3.frac (74561860365622459331769880722864483140550361) (100064999523674466841210699602706177600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100064999523674466841210699602706177600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819283794042 : Int) * 100064999523674466841210699602706177600000000 ≤ (74561860365622459331769880722864483140550361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45428776750037653415832164643962156414427136 rfl
  have hInt18 : (74561860365622459331769880722864483140550361 : Int) * 1099511627776 < ((819283794042 : Int)+1) * 100064999523674466841210699602706177600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54636222773636813425378534958744021185572863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082F04LogArgument / pow2z q11EdgeS000G023082F04LogK)) = N3.frac (819283794042) 1099511627776 := root129_rdn_cert (819283794042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F04LogDown = N3.frac (409641897021) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819283794042 : Int) * 549755813888 = (409641897021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082F04LogArgument / pow2z q11EdgeS000G023082F04LogK)) = q11EdgeS000G023082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F04LogUp_exact : rup (q11EdgeS000G023082F04LogArgument / pow2z q11EdgeS000G023082F04LogK) = q11EdgeS000G023082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogArgument = N3.frac (74561860365622459331769880722864483140550361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100064999523674466841210699602706177600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74561860365622459331769880722864483140550361 : Int) * 1 * (100064999523674466841210699602706177600000000 : Int) = (74561860365622459331769880722864483140550361 : Int) * 1563515617557413544393917181292284025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F04LogArgument / pow2z q11EdgeS000G023082F04LogK) = N3.frac (74561860365622459331769880722864483140550361) (100064999523674466841210699602706177600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100064999523674466841210699602706177600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819283794043 : Int)-1) * 100064999523674466841210699602706177600000000 < (74561860365622459331769880722864483140550361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45428776750037653415832164643962156414427135 rfl
  have hInt18 : (74561860365622459331769880722864483140550361 : Int) * 1099511627776 ≤ (819283794043 : Int) * 100064999523674466841210699602706177600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54636222773636813425378534958744021185572864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082F04LogArgument / pow2z q11EdgeS000G023082F04LogK)) = N3.frac (819283794043) 1099511627776 := root129_rup_cert (819283794043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F04LogUp = N3.frac (819283794043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819283794043 : Int) * 1099511627776 = (819283794043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082F04LogArgument / pow2z q11EdgeS000G023082F04LogK)) = q11EdgeS000G023082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F04LogY_exact : logCoordinate q11EdgeS000G023082F04LogDown = q11EdgeS000G023082F04LogY := by
  have hBridge1 : q11EdgeS000G023082F04LogDown = N3.frac (409641897021) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409641897021 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140113916867 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082F04LogDown - (1 : Rat)) = N3.frac (-140113916867) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409641897021 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959397710909 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082F04LogDown + (1 : Rat)) = N3.frac (959397710909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140113916867 : Int) * 549755813888 * (959397710909 : Int) = (-140113916867 : Int) * 549755813888 * (959397710909 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082F04LogDown - (1 : Rat)) / (q11EdgeS000G023082F04LogDown + (1 : Rat))) = N3.frac (-140113916867) (959397710909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082F04LogDown = ((q11EdgeS000G023082F04LogDown - (1 : Rat)) / (q11EdgeS000G023082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082F04LogDown = N3.frac (-140113916867) (959397710909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt23 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140113916867 : Int) * 959397710909 = (-140113916867 : Int) * 959397710909 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082F04LogDown = q11EdgeS000G023082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082F04LogH0 : Rat := ((2305720101005617928532692700159367586944578112823654101628793289818157896130246702734801251904525767301912765911956668728908 : Rat) / 2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465)
def q11EdgeS000G023082F04LogH1 : Rat := ((839805902801780432137255963572581459150986793520619378550287690428404055477888294760054365074555587 : Rat) / 2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265)
def q11EdgeS000G023082F04LogH2 : Rat := ((548784440251349057837722016822253371859014819742784397671058469638965153888 : Rat) / 2702061978742715251732350891491722407307941026505740408456443112020771132065)
def q11EdgeS000G023082F04LogH3 : Rat := ((85290169227764223904031082520758203956131455223455 : Rat) / 587121448685716079792004166084516523140493461115973)
def q11EdgeS000G023082F04LogH4 : Rat := ((10301570831970033797530292 : Rat) / 91123952802045484623021819)
def q11EdgeS000G023082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F04LogP1 : Rat := ((19631909699812587095689 : Rat) / 920443967697429137606281)
def q11EdgeS000G023082F04LogP2 : Rat := ((385411878461595543571938538163302284042384721 : Rat) / 847217097670585973725835737495694838586570650961)
def q11EdgeS000G023082F04LogP3 : Rat := ((7566371195193187469828267067676122545726275622680690510014978567769 : Rat) / 779815866881014502664459131743642830391902172151728833609363091492286041)
def q11EdgeS000G023082F04LogP4 : Rat := ((148542316059295694862053766033659417448275026225976879810989136698015495493801992574247841 : Rat) / 717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521)
def q11EdgeS000G023082F04LogP5 : Rat := ((2916169335477114180264838388654492507100536341226112327454991778897881121892831951337128995404059056811868657449 : Rat) / 660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401)
def q11EdgeS000G023082F04LogP6 : Rat := ((57249973063449184238924384473762106037153554440245925189278241983525707833916889682187356053331453651880650892503724701872410525637361 : Rat) / 608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681)
theorem q11EdgeS000G023082F04LogH6_exact : hsum (q11EdgeS000G023082F04LogY ^ 2) 6 0 = q11EdgeS000G023082F04LogH6 := by
  have hBridge1 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt2 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge6 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge8 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082F04LogH5_exact : hsum (q11EdgeS000G023082F04LogY ^ 2) 5 1 = q11EdgeS000G023082F04LogH5 := by
  have hBridge1 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt2 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge6 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge8 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19631909699812587095689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920443967697429137606281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH6)) = q11EdgeS000G023082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 5 0 q11EdgeS000G023082F04LogH6 q11EdgeS000G023082F04LogH5 q11EdgeS000G023082F04LogH6_exact hBridge32
theorem q11EdgeS000G023082F04LogH4_exact : hsum (q11EdgeS000G023082F04LogY ^ 2) 4 2 = q11EdgeS000G023082F04LogH4 := by
  have hBridge1 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt2 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge6 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge8 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogH4 = N3.frac (10301570831970033797530292) (91123952802045484623021819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10124883644671720513669091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19631909699812587095689 : Int) * (1 : Int) * (10124883644671720513669091 : Int) = (19631909699812587095689 : Int) * 920443967697429137606281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH5) = N3.frac (19631909699812587095689) (10124883644671720513669091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10124883644671720513669091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91123952802045484623021819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10124883644671720513669091 + (19631909699812587095689 : Int) * 9) * (91123952802045484623021819 : Int) = (10301570831970033797530292 : Int) * 9 * 10124883644671720513669091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH5)) = N3.frac (10301570831970033797530292) (91123952802045484623021819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91123952802045484623021819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91123952802045484623021819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10301570831970033797530292 : Int) * 91123952802045484623021819 = (10301570831970033797530292 : Int) * 91123952802045484623021819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH5)) = q11EdgeS000G023082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 4 1 q11EdgeS000G023082F04LogH5 q11EdgeS000G023082F04LogH4 q11EdgeS000G023082F04LogH5_exact hBridge32
theorem q11EdgeS000G023082F04LogH3_exact : hsum (q11EdgeS000G023082F04LogY ^ 2) 3 3 = q11EdgeS000G023082F04LogH3 := by
  have hBridge1 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt2 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge6 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge8 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogH3 = N3.frac (85290169227764223904031082520758203956131455223455) (587121448685716079792004166084516523140493461115973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F04LogH4 = N3.frac (10301570831970033797530292) (91123952802045484623021819) := rfl
  have hInt19 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91123952802045484623021819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83874492669388011398857738012073789020070494445139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19631909699812587095689 : Int) * (10301570831970033797530292 : Int) * (83874492669388011398857738012073789020070494445139 : Int) = (202239508339458929310477786954916419437280111188 : Int) * 920443967697429137606281 * 91123952802045484623021819 := rfl
  have hBridge23 : ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH4) = N3.frac (202239508339458929310477786954916419437280111188) (83874492669388011398857738012073789020070494445139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83874492669388011398857738012073789020070494445139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587121448685716079792004166084516523140493461115973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83874492669388011398857738012073789020070494445139 + (202239508339458929310477786954916419437280111188 : Int) * 7) * (587121448685716079792004166084516523140493461115973 : Int) = (85290169227764223904031082520758203956131455223455 : Int) * 7 * 83874492669388011398857738012073789020070494445139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH4)) = N3.frac (85290169227764223904031082520758203956131455223455) (587121448685716079792004166084516523140493461115973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587121448685716079792004166084516523140493461115973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587121448685716079792004166084516523140493461115973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85290169227764223904031082520758203956131455223455 : Int) * 587121448685716079792004166084516523140493461115973 = (85290169227764223904031082520758203956131455223455 : Int) * 587121448685716079792004166084516523140493461115973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH4)) = q11EdgeS000G023082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 3 2 q11EdgeS000G023082F04LogH4 q11EdgeS000G023082F04LogH3 q11EdgeS000G023082F04LogH4_exact hBridge32
theorem q11EdgeS000G023082F04LogH2_exact : hsum (q11EdgeS000G023082F04LogY ^ 2) 2 4 = q11EdgeS000G023082F04LogH2 := by
  have hBridge1 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt2 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge6 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge8 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogH2 = N3.frac (548784440251349057837722016822253371859014819742784397671058469638965153888) (2702061978742715251732350891491722407307941026505740408456443112020771132065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F04LogH3 = N3.frac (85290169227764223904031082520758203956131455223455) (587121448685716079792004166084516523140493461115973) := rfl
  have hInt19 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587121448685716079792004166084516523140493461115973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540412395748543050346470178298344481461588205301148081691288622404154226413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19631909699812587095689 : Int) * (85290169227764223904031082520758203956131455223455 : Int) * (540412395748543050346470178298344481461588205301148081691288622404154226413 : Int) = (1674408900561201498250367704781778079485322888327263195953969446962185495 : Int) * 920443967697429137606281 * 587121448685716079792004166084516523140493461115973 := rfl
  have hBridge23 : ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH3) = N3.frac (1674408900561201498250367704781778079485322888327263195953969446962185495) (540412395748543050346470178298344481461588205301148081691288622404154226413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540412395748543050346470178298344481461588205301148081691288622404154226413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2702061978742715251732350891491722407307941026505740408456443112020771132065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 540412395748543050346470178298344481461588205301148081691288622404154226413 + (1674408900561201498250367704781778079485322888327263195953969446962185495 : Int) * 5) * (2702061978742715251732350891491722407307941026505740408456443112020771132065 : Int) = (548784440251349057837722016822253371859014819742784397671058469638965153888 : Int) * 5 * 540412395748543050346470178298344481461588205301148081691288622404154226413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH3)) = N3.frac (548784440251349057837722016822253371859014819742784397671058469638965153888) (2702061978742715251732350891491722407307941026505740408456443112020771132065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2702061978742715251732350891491722407307941026505740408456443112020771132065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2702061978742715251732350891491722407307941026505740408456443112020771132065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548784440251349057837722016822253371859014819742784397671058469638965153888 : Int) * 2702061978742715251732350891491722407307941026505740408456443112020771132065 = (548784440251349057837722016822253371859014819742784397671058469638965153888 : Int) * 2702061978742715251732350891491722407307941026505740408456443112020771132065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH3)) = q11EdgeS000G023082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 2 3 q11EdgeS000G023082F04LogH3 q11EdgeS000G023082F04LogH2 q11EdgeS000G023082F04LogH3_exact hBridge32
theorem q11EdgeS000G023082F04LogH1_exact : hsum (q11EdgeS000G023082F04LogY ^ 2) 1 5 = q11EdgeS000G023082F04LogH1 := by
  have hBridge1 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt2 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge6 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge8 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogH1 = N3.frac (839805902801780432137255963572581459150986793520619378550287690428404055477888294760054365074555587) (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F04LogH2 = N3.frac (548784440251349057837722016822253371859014819742784397671058469638965153888) (2702061978742715251732350891491722407307941026505740408456443112020771132065) := rfl
  have hInt19 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2702061978742715251732350891491722407307941026505740408456443112020771132065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19631909699812587095689 : Int) * (548784440251349057837722016822253371859014819742784397671058469638965153888 : Int) * (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 : Int) = (10773686575676680720862044110191158145951773168676509877051924813418925650351286438497324866388832 : Int) * 920443967697429137606281 * 2702061978742715251732350891491722407307941026505740408456443112020771132065 := rfl
  have hBridge23 : ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH2) = N3.frac (10773686575676680720862044110191158145951773168676509877051924813418925650351286438497324866388832) (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 + (10773686575676680720862044110191158145951773168676509877051924813418925650351286438497324866388832 : Int) * 3) * (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 : Int) = (839805902801780432137255963572581459150986793520619378550287690428404055477888294760054365074555587 : Int) * 3 * 2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH2)) = N3.frac (839805902801780432137255963572581459150986793520619378550287690428404055477888294760054365074555587) (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (839805902801780432137255963572581459150986793520619378550287690428404055477888294760054365074555587 : Int) * 2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 = (839805902801780432137255963572581459150986793520619378550287690428404055477888294760054365074555587 : Int) * 2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH2)) = q11EdgeS000G023082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 1 4 q11EdgeS000G023082F04LogH2 q11EdgeS000G023082F04LogH1 q11EdgeS000G023082F04LogH2_exact hBridge32
theorem q11EdgeS000G023082F04LogH0_exact : hsum (q11EdgeS000G023082F04LogY ^ 2) 0 6 = q11EdgeS000G023082F04LogH0 := by
  have hBridge1 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt2 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge6 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge8 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F04LogH0 = N3.frac (2305720101005617928532692700159367586944578112823654101628793289818157896130246702734801251904525767301912765911956668728908) (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F04LogH1 = N3.frac (839805902801780432137255963572581459150986793520619378550287690428404055477888294760054365074555587) (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265) := rfl
  have hInt19 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19631909699812587095689 : Int) * (839805902801780432137255963572581459150986793520619378550287690428404055477888294760054365074555587 : Int) * (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 : Int) = (16486993649174139979643984039714836820827269085582228084534060293114285379427913669570648647872296020187618353392718564443 : Int) * 920443967697429137606281 * 2487096648678311254249181758387170903015105061055828606019707296844955389482611024964671120624500265 := rfl
  have hBridge23 : ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH1) = N3.frac (16486993649174139979643984039714836820827269085582228084534060293114285379427913669570648647872296020187618353392718564443) (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 + (16486993649174139979643984039714836820827269085582228084534060293114285379427913669570648647872296020187618353392718564443 : Int) * 1) * (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 : Int) = (2305720101005617928532692700159367586944578112823654101628793289818157896130246702734801251904525767301912765911956668728908 : Int) * 1 * 2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH1)) = N3.frac (2305720101005617928532692700159367586944578112823654101628793289818157896130246702734801251904525767301912765911956668728908) (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2305720101005617928532692700159367586944578112823654101628793289818157896130246702734801251904525767301912765911956668728908 : Int) * 2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 = (2305720101005617928532692700159367586944578112823654101628793289818157896130246702734801251904525767301912765911956668728908 : Int) * 2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F04LogY ^ 2) * q11EdgeS000G023082F04LogH1)) = q11EdgeS000G023082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 0 5 q11EdgeS000G023082F04LogH1 q11EdgeS000G023082F04LogH0 q11EdgeS000G023082F04LogH1_exact hBridge32
theorem q11EdgeS000G023082F04LogP0_exact : (q11EdgeS000G023082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F04LogP0 := by
  have hBridge1 : q11EdgeS000G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082F04LogP1_exact : (q11EdgeS000G023082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F04LogP1 := by
  have hBridge1 : q11EdgeS000G023082F04LogP1 = N3.frac (19631909699812587095689) (920443967697429137606281) := rfl
  have hBridge2 : q11EdgeS000G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt4 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge8 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge10 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19631909699812587095689 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 1 * 920443967697429137606281 := rfl
  have hBridge15 : (q11EdgeS000G023082F04LogP0 * (q11EdgeS000G023082F04LogY ^ 2)) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19631909699812587095689 : Int) * 920443967697429137606281 = (19631909699812587095689 : Int) * 920443967697429137606281 := rfl
  have hBridge19 : (q11EdgeS000G023082F04LogP0 * (q11EdgeS000G023082F04LogY ^ 2)) = q11EdgeS000G023082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 0 q11EdgeS000G023082F04LogP0 q11EdgeS000G023082F04LogP1 q11EdgeS000G023082F04LogP0_exact hBridge19
theorem q11EdgeS000G023082F04LogP2_exact : (q11EdgeS000G023082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F04LogP2 := by
  have hBridge1 : q11EdgeS000G023082F04LogP2 = N3.frac (385411878461595543571938538163302284042384721) (847217097670585973725835737495694838586570650961) := rfl
  have hBridge2 : q11EdgeS000G023082F04LogP1 = N3.frac (19631909699812587095689) (920443967697429137606281) := rfl
  have hBridge3 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt4 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge8 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge10 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge9.trans hBridge8
  have hInt11 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847217097670585973725835737495694838586570650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19631909699812587095689 : Int) * (19631909699812587095689 : Int) * (847217097670585973725835737495694838586570650961 : Int) = (385411878461595543571938538163302284042384721 : Int) * 920443967697429137606281 * 920443967697429137606281 := rfl
  have hBridge15 : (q11EdgeS000G023082F04LogP1 * (q11EdgeS000G023082F04LogY ^ 2)) = N3.frac (385411878461595543571938538163302284042384721) (847217097670585973725835737495694838586570650961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847217097670585973725835737495694838586570650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847217097670585973725835737495694838586570650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (385411878461595543571938538163302284042384721 : Int) * 847217097670585973725835737495694838586570650961 = (385411878461595543571938538163302284042384721 : Int) * 847217097670585973725835737495694838586570650961 := rfl
  have hBridge19 : (q11EdgeS000G023082F04LogP1 * (q11EdgeS000G023082F04LogY ^ 2)) = q11EdgeS000G023082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 1 q11EdgeS000G023082F04LogP1 q11EdgeS000G023082F04LogP2 q11EdgeS000G023082F04LogP1_exact hBridge19
theorem q11EdgeS000G023082F04LogP3_exact : (q11EdgeS000G023082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F04LogP3 := by
  have hBridge1 : q11EdgeS000G023082F04LogP3 = N3.frac (7566371195193187469828267067676122545726275622680690510014978567769) (779815866881014502664459131743642830391902172151728833609363091492286041) := rfl
  have hBridge2 : q11EdgeS000G023082F04LogP2 = N3.frac (385411878461595543571938538163302284042384721) (847217097670585973725835737495694838586570650961) := rfl
  have hBridge3 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt4 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge8 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge10 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge9.trans hBridge8
  have hInt11 : (847217097670585973725835737495694838586570650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779815866881014502664459131743642830391902172151728833609363091492286041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385411878461595543571938538163302284042384721 : Int) * (19631909699812587095689 : Int) * (779815866881014502664459131743642830391902172151728833609363091492286041 : Int) = (7566371195193187469828267067676122545726275622680690510014978567769 : Int) * 847217097670585973725835737495694838586570650961 * 920443967697429137606281 := rfl
  have hBridge15 : (q11EdgeS000G023082F04LogP2 * (q11EdgeS000G023082F04LogY ^ 2)) = N3.frac (7566371195193187469828267067676122545726275622680690510014978567769) (779815866881014502664459131743642830391902172151728833609363091492286041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779815866881014502664459131743642830391902172151728833609363091492286041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779815866881014502664459131743642830391902172151728833609363091492286041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7566371195193187469828267067676122545726275622680690510014978567769 : Int) * 779815866881014502664459131743642830391902172151728833609363091492286041 = (7566371195193187469828267067676122545726275622680690510014978567769 : Int) * 779815866881014502664459131743642830391902172151728833609363091492286041 := rfl
  have hBridge19 : (q11EdgeS000G023082F04LogP2 * (q11EdgeS000G023082F04LogY ^ 2)) = q11EdgeS000G023082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 2 q11EdgeS000G023082F04LogP2 q11EdgeS000G023082F04LogP3 q11EdgeS000G023082F04LogP2_exact hBridge19
theorem q11EdgeS000G023082F04LogP4_exact : (q11EdgeS000G023082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F04LogP4 := by
  have hBridge1 : q11EdgeS000G023082F04LogP4 = N3.frac (148542316059295694862053766033659417448275026225976879810989136698015495493801992574247841) (717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521) := rfl
  have hBridge2 : q11EdgeS000G023082F04LogP3 = N3.frac (7566371195193187469828267067676122545726275622680690510014978567769) (779815866881014502664459131743642830391902172151728833609363091492286041) := rfl
  have hBridge3 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt4 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge8 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge10 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge9.trans hBridge8
  have hInt11 : (779815866881014502664459131743642830391902172151728833609363091492286041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7566371195193187469828267067676122545726275622680690510014978567769 : Int) * (19631909699812587095689 : Int) * (717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521 : Int) = (148542316059295694862053766033659417448275026225976879810989136698015495493801992574247841 : Int) * 779815866881014502664459131743642830391902172151728833609363091492286041 * 920443967697429137606281 := rfl
  have hBridge15 : (q11EdgeS000G023082F04LogP3 * (q11EdgeS000G023082F04LogY ^ 2)) = N3.frac (148542316059295694862053766033659417448275026225976879810989136698015495493801992574247841) (717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148542316059295694862053766033659417448275026225976879810989136698015495493801992574247841 : Int) * 717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521 = (148542316059295694862053766033659417448275026225976879810989136698015495493801992574247841 : Int) * 717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521 := rfl
  have hBridge19 : (q11EdgeS000G023082F04LogP3 * (q11EdgeS000G023082F04LogY ^ 2)) = q11EdgeS000G023082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 3 q11EdgeS000G023082F04LogP3 q11EdgeS000G023082F04LogP4 q11EdgeS000G023082F04LogP3_exact hBridge19
theorem q11EdgeS000G023082F04LogP5_exact : (q11EdgeS000G023082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F04LogP5 := by
  have hBridge1 : q11EdgeS000G023082F04LogP5 = N3.frac (2916169335477114180264838388654492507100536341226112327454991778897881121892831951337128995404059056811868657449) (660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401) := rfl
  have hBridge2 : q11EdgeS000G023082F04LogP4 = N3.frac (148542316059295694862053766033659417448275026225976879810989136698015495493801992574247841) (717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521) := rfl
  have hBridge3 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt4 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge8 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge10 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge9.trans hBridge8
  have hInt11 : (717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148542316059295694862053766033659417448275026225976879810989136698015495493801992574247841 : Int) * (19631909699812587095689 : Int) * (660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401 : Int) = (2916169335477114180264838388654492507100536341226112327454991778897881121892831951337128995404059056811868657449 : Int) * 717776810585371213347527202997740520350679671300383436080723606593060718465400007204811290223521 * 920443967697429137606281 := rfl
  have hBridge15 : (q11EdgeS000G023082F04LogP4 * (q11EdgeS000G023082F04LogY ^ 2)) = N3.frac (2916169335477114180264838388654492507100536341226112327454991778897881121892831951337128995404059056811868657449) (660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2916169335477114180264838388654492507100536341226112327454991778897881121892831951337128995404059056811868657449 : Int) * 660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401 = (2916169335477114180264838388654492507100536341226112327454991778897881121892831951337128995404059056811868657449 : Int) * 660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401 := rfl
  have hBridge19 : (q11EdgeS000G023082F04LogP4 * (q11EdgeS000G023082F04LogY ^ 2)) = q11EdgeS000G023082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 4 q11EdgeS000G023082F04LogP4 q11EdgeS000G023082F04LogP5 q11EdgeS000G023082F04LogP4_exact hBridge19
theorem q11EdgeS000G023082F04LogP6_exact : (q11EdgeS000G023082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F04LogP6 := by
  have hBridge1 : q11EdgeS000G023082F04LogP6 = N3.frac (57249973063449184238924384473762106037153554440245925189278241983525707833916889682187356053331453651880650892503724701872410525637361) (608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681) := rfl
  have hBridge2 : q11EdgeS000G023082F04LogP5 = N3.frac (2916169335477114180264838388654492507100536341226112327454991778897881121892831951337128995404059056811868657449) (660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401) := rfl
  have hBridge3 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hInt4 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge8 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge10 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge9.trans hBridge8
  have hInt11 : (660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2916169335477114180264838388654492507100536341226112327454991778897881121892831951337128995404059056811868657449 : Int) * (19631909699812587095689 : Int) * (608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681 : Int) = (57249973063449184238924384473762106037153554440245925189278241983525707833916889682187356053331453651880650892503724701872410525637361 : Int) * 660673335456405133781543641015772799458513952016759559464432678073605659668345970870196422296292488104393981979383535401 * 920443967697429137606281 := rfl
  have hBridge15 : (q11EdgeS000G023082F04LogP5 * (q11EdgeS000G023082F04LogY ^ 2)) = N3.frac (57249973063449184238924384473762106037153554440245925189278241983525707833916889682187356053331453651880650892503724701872410525637361) (608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57249973063449184238924384473762106037153554440245925189278241983525707833916889682187356053331453651880650892503724701872410525637361 : Int) * 608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681 = (57249973063449184238924384473762106037153554440245925189278241983525707833916889682187356053331453651880650892503724701872410525637361 : Int) * 608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681 := rfl
  have hBridge19 : (q11EdgeS000G023082F04LogP5 * (q11EdgeS000G023082F04LogY ^ 2)) = q11EdgeS000G023082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04LogY ^ 2) 5 q11EdgeS000G023082F04LogP5 q11EdgeS000G023082F04LogP6 q11EdgeS000G023082F04LogP5_exact hBridge19
def q11EdgeS000G023082F04LogPositive : QI := ⟨((2124637024851 : Rat) / 549755813888), ((2124637024883 : Rat) / 549755813888)⟩
theorem q11EdgeS000G023082F04LogPositive_exact : logPos q11EdgeS000G023082F04LogArgument q11EdgeS000G023082F04LogK = q11EdgeS000G023082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082F04LogArgument q11EdgeS000G023082F04LogK q11EdgeS000G023082F04LogDown q11EdgeS000G023082F04LogUp q11EdgeS000G023082F04LogY q11EdgeS000G023082F04LogH0 q11EdgeS000G023082F04LogP6 q11EdgeS000G023082F04LogPositive
    q11EdgeS000G023082F04LogDown_exact q11EdgeS000G023082F04LogUp_exact q11EdgeS000G023082F04LogY_exact q11EdgeS000G023082F04LogH0_exact q11EdgeS000G023082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F04LogDown = N3.frac (409641897021) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082F04LogUp = N3.frac (819283794043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082F04LogY = N3.frac (-140113916867) (959397710909) := rfl
  have hBridge7 : q11EdgeS000G023082F04LogH0 = N3.frac (2305720101005617928532692700159367586944578112823654101628793289818157896130246702734801251904525767301912765911956668728908) (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465) := rfl
  have hBridge8 : q11EdgeS000G023082F04LogP6 = N3.frac (57249973063449184238924384473762106037153554440245925189278241983525707833916889682187356053331453651880650892503724701872410525637361) (608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409641897021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409641897020 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959397710909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959397710908 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140113916867 : Int) * 1 < (0 : Int) * 959397710909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140113916866 rfl
  have hBridge16 : q11EdgeS000G023082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082F04LogY) = N3.frac (140113916867) (959397710909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140113916867) (959397710909))
  have hInt18 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140113916867 : Int) * (2305720101005617928532692700159367586944578112823654101628793289818157896130246702734801251904525767301912765911956668728908 : Int) * (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 : Int) = (-323063474550871993538394452281787387728447012236561217426780312303108813005473007511184804157118248780799592173073928123588474071691236 : Int) * 959397710909 * 2289233107356443788553048716119652750123750843738071873544259229525043610750818789065230603256653471281725147558563950164465 := rfl
  have hBridge22 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0) = N3.frac (-323063474550871993538394452281787387728447012236561217426780312303108813005473007511184804157118248780799592173073928123588474071691236) (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-323063474550871993538394452281787387728447012236561217426780312303108813005473007511184804157118248780799592173073928123588474071691236 : Int) * (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 : Int) = (-646126949101743987076788904563574775456894024473122434853560624606217626010946015022369608314236497561599184346147856247176948143382472 : Int) * 1 * 2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) = N3.frac (-646126949101743987076788904563574775456894024473122434853560624606217626010946015022369608314236497561599184346147856247176948143382472) (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583422015092563007838412929919238430380625625211535318390903412704566812115620433745338045000105414743196476170530930705117275830554707928342213663049906029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140113916867 : Int) * (57249973063449184238924384473762106037153554440245925189278241983525707833916889682187356053331453651880650892503724701872410525637361 : Int) * (583422015092563007838412929919238430380625625211535318390903412704566812115620433745338045000105414743196476170530930705117275830554707928342213663049906029 : Int) = (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987 : Int) * 959397710909 * 608112786239388131483875564389658114099966321052263020884630136046955978713913595952183986638419400530853092288479060279276474442171008163453681 := rfl
  have hBridge32 : ((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) = N3.frac (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987) (583422015092563007838412929919238430380625625211535318390903412704566812115620433745338045000105414743196476170530930705117275830554707928342213663049906029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959397710909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140113916867 : Int) * (-140113916867 : Int) * (920443967697429137606281 : Int) = (19631909699812587095689 : Int) * 959397710909 * 959397710909 := rfl
  have hBridge37 : (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) = N3.frac (19631909699812587095689) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082F04LogY ^ 2) = (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogY) := pow_two q11EdgeS000G023082F04LogY
  have hBridge39 : (q11EdgeS000G023082F04LogY ^ 2) = N3.frac (19631909699812587095689) (920443967697429137606281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920443967697429137606281 - (19631909699812587095689 : Int) * 1) * (920443967697429137606281 : Int) = (900812057997616550510592 : Int) * 1 * 920443967697429137606281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2)) = N3.frac (900812057997616550510592) (920443967697429137606281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (583422015092563007838412929919238430380625625211535318390903412704566812115620433745338045000105414743196476170530930705117275830554707928342213663049906029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920443967697429137606281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (570978358858026218418797312472873324095820584495109559059656345998199630860162453742985613202315750284502174741406097261976287147523503748683939438110179328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900812057997616550510592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987 : Int) * 920443967697429137606281 * (570978358858026218418797312472873324095820584495109559059656345998199630860162453742985613202315750284502174741406097261976287147523503748683939438110179328 : Int) = (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987 : Int) * 583422015092563007838412929919238430380625625211535318390903412704566812115620433745338045000105414743196476170530930705117275830554707928342213663049906029 * (900812057997616550510592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))) = N3.frac (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987) (570978358858026218418797312472873324095820584495109559059656345998199630860162453742985613202315750284502174741406097261976287147523503748683939438110179328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (570978358858026218418797312472873324095820584495109559059656345998199630860162453742985613202315750284502174741406097261976287147523503748683939438110179328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987 : Int) * (285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664 : Int) = (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987 : Int) * 1 * 570978358858026218418797312472873324095820584495109559059656345998199630860162453742985613202315750284502174741406097261976287147523503748683939438110179328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2)))) = N3.frac (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987) (285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G023082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G023082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G023082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819283794043 : Int) * 549755813888 - (409641897021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G023082F04LogUp - q11EdgeS000G023082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819283794042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409641897021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819283794042 : Int) = (1 : Int) * 1099511627776 * (409641897021 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082F04LogUp - q11EdgeS000G023082F04LogDown) / q11EdgeS000G023082F04LogDown) = N3.frac (1) (819283794042) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6729387800826737574221539754144578462557885460120934088917378363550209935137628919113759012741578485495918488023714717730434812810098437038060714806298542080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-646126949101743987076788904563574775456894024473122434853560624606217626010946015022369608314236497561599184346147856247176948143382472 : Int) * 285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664 - (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987 : Int) * 2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685) * (6729387800826737574221539754144578462557885460120934088917378363550209935137628919113759012741578485495918488023714717730434812810098437038060714806298542080 : Int) = (-1979724308855960411388903290055064593543256394426218052582079206064942034113322260951167287311644323387728421162581821943678889424870927369489260969205409161 : Int) * 2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 * 285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) = N3.frac (-1979724308855960411388903290055064593543256394426218052582079206064942034113322260951167287311644323387728421162581821943678889424870927369489260969205409161) (6729387800826737574221539754144578462557885460120934088917378363550209935137628919113759012741578485495918488023714717730434812810098437038060714806298542080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6729387800826737574221539754144578462557885460120934088917378363550209935137628919113759012741578485495918488023714717730434812810098437038060714806298542080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (641764431078599698469308829702813955550945802700131806270349346499463075174105541144729520105512474584190224459048721097033959656724780753904410820608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1979724308855960411388903290055064593543256394426218052582079206064942034113322260951167287311644323387728421162581821943678889424870927369489260969205409161 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 6729387800826737574221539754144578462557885460120934088917378363550209935137628919113759012741578485495918488023714717730434812810098437038060714806298542080) * (641764431078599698469308829702813955550945802700131806270349346499463075174105541144729520105512474584190224459048721097033959656724780753904410820608000000000000000000000 : Int) = (2480222013222627954823186779158499062668329194876556913667258482361749773553653776411573068574342459421406369292301359479398816426643899832147696436733729807972926005627591 : Int) * 6729387800826737574221539754144578462557885460120934088917378363550209935137628919113759012741578485495918488023714717730434812810098437038060714806298542080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) + ((q11EdgeS000G023082F04LogK : Rat) * L2.lo)) = N3.frac (2480222013222627954823186779158499062668329194876556913667258482361749773553653776411573068574342459421406369292301359479398816426643899832147696436733729807972926005627591) (641764431078599698469308829702813955550945802700131806270349346499463075174105541144729520105512474584190224459048721097033959656724780753904410820608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-646126949101743987076788904563574775456894024473122434853560624606217626010946015022369608314236497561599184346147856247176948143382472 : Int) * 285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664 + (8021517966450108316731617871655849268024571940154176281006032837011630210998761723917209256775012515375869077358116236366005287630048971343267987 : Int) * 2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685) * (47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560 : Int) = (-13858070159344621950793787285864018257156364502535417627823676269722603402579417857028579642288831208978344818064035958077573867973314746668508666241159428417 : Int) * 2196285002934869219068526555558356217416693125955363512251679221504422867442731569026649560646646500971535876812186503807076475074648685 * 285489179429013109209398656236436662047910292247554779529828172999099815430081226871492806601157875142251087370703048630988143573761751874341969719055089664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) = N3.frac (-13858070159344621950793787285864018257156364502535417627823676269722603402579417857028579642288831208978344818064035958077573867973314746668508666241159428417) (47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819283794042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13858070159344621950793787285864018257156364502535417627823676269722603402579417857028579642288831208978344818064035958077573867973314746668508666241159428417 : Int) * 819283794042 + (1 : Int) * 47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560) * (47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560 : Int) = (-13858070159287125738921479309855263172118463294317068141619051233282754823059757751062736897957395162255723162696443858616703615672490530569055255127928764737 : Int) * 47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560 * 819283794042 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) + ((q11EdgeS000G023082F04LogUp - q11EdgeS000G023082F04LogDown) / q11EdgeS000G023082F04LogDown)) = N3.frac (-13858070159287125738921479309855263172118463294317068141619051233282754823059757751062736897957395162255723162696443858616703615672490530569055255127928764737) (47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4492351017550197889285161807919697688856620618900922643892445425496241526218738788013106640738587322089331571213341047679237717597073465277330875744256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13858070159287125738921479309855263172118463294317068141619051233282754823059757751062736897957395162255723162696443858616703615672490530569055255127928764737 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560) * (4492351017550197889285161807919697688856620618900922643892445425496241526218738788013106640738587322089331571213341047679237717597073465277330875744256000000000000000000000 : Int) = (17361554092816326166730015851799781215701775827944008682563026478439684656737685425251241480563981611936511613852488376007345554364730906762088302565922618526873576180577423 : Int) * 47105714605787163019550778279012049237905198220846538622421648544851469545963402433796313089191049398471429416166003024113043689670689059266425003644089794560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) + ((q11EdgeS000G023082F04LogUp - q11EdgeS000G023082F04LogDown) / q11EdgeS000G023082F04LogDown)) + ((q11EdgeS000G023082F04LogK : Rat) * L2.hi)) = N3.frac (17361554092816326166730015851799781215701775827944008682563026478439684656737685425251241480563981611936511613852488376007345554364730906762088302565922618526873576180577423) (4492351017550197889285161807919697688856620618900922643892445425496241526218738788013106640738587322089331571213341047679237717597073465277330875744256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (641764431078599698469308829702813955550945802700131806270349346499463075174105541144729520105512474584190224459048721097033959656724780753904410820608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249274049702 : Int) * 641764431078599698469308829702813955550945802700131806270349346499463075174105541144729520105512474584190224459048721097033959656724780753904410820608000000000000000000000 ≤ (2480222013222627954823186779158499062668329194876556913667258482361749773553653776411573068574342459421406369292301359479398816426643899832147696436733729807972926005627591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218049502047864472061413850375973445038444769010591330848199385891348228995263960760526016860400608330117551814102735995643129343942467316553063989267775385194316867567616 rfl
  have hInt115 : (2480222013222627954823186779158499062668329194876556913667258482361749773553653776411573068574342459421406369292301359479398816426643899832147696436733729807972926005627591 : Int) * 1099511627776 < ((4249274049702 : Int)+1) * 641764431078599698469308829702813955550945802700131806270349346499463075174105541144729520105512474584190224459048721097033959656724780753904410820608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423714929030735226407894979326840510512501033689540475422149960608114846178841580384203503245111866254072672644945985101390830312782313437351346831340224614805683132432383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) + ((q11EdgeS000G023082F04LogK : Rat) * L2.lo))) = N3.frac (4249274049702) 1099511627776 := root129_rdn_cert (4249274049702 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4492351017550197889285161807919697688856620618900922643892445425496241526218738788013106640738587322089331571213341047679237717597073465277330875744256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249274049766 : Int)-1) * 4492351017550197889285161807919697688856620618900922643892445425496241526218738788013106640738587322089331571213341047679237717597073465277330875744256000000000000000000000 < (17361554092816326166730015851799781215701775827944008682563026478439684656737685425251241480563981611936511613852488376007345554364730906762088302565922618526873576180577423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105797589547487868417775474644501047242827643707994734543830663719710789481800869683807816425829402494036183892843250630612586974315895637674286839220946469023278325301247 rfl
  have hInt119 : (17361554092816326166730015851799781215701775827944008682563026478439684656737685425251241480563981611936511613852488376007345554364730906762088302565922618526873576180577423 : Int) * 1099511627776 ≤ (4249274049766 : Int) * 4492351017550197889285161807919697688856620618900922643892445425496241526218738788013106640738587322089331571213341047679237717597073465277330875744256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2386553428002710020867386333275196641613792975192927909348614761776530736736937918329298824312757919595295387320497797048625130622757569639656588905035053530976721674698752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) + ((q11EdgeS000G023082F04LogUp - q11EdgeS000G023082F04LogDown) / q11EdgeS000G023082F04LogDown)) + ((q11EdgeS000G023082F04LogK : Rat) * L2.hi))) = N3.frac (4249274049766) 1099511627776 := root129_rup_cert (4249274049766 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082F04LogPositive.lo = N3.frac (2124637024851) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G023082F04LogPositive.hi = N3.frac (2124637024883) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249274049702 : Int) * 549755813888 = (2124637024851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) + ((q11EdgeS000G023082F04LogK : Rat) * L2.lo))) = q11EdgeS000G023082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249274049766 : Int) * 549755813888 = (2124637024883 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082F04LogY * q11EdgeS000G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F04LogY) * q11EdgeS000G023082F04LogP6) / ((1 : Rat) - (q11EdgeS000G023082F04LogY ^ 2))))) + ((q11EdgeS000G023082F04LogUp - q11EdgeS000G023082F04LogDown) / q11EdgeS000G023082F04LogDown)) + ((q11EdgeS000G023082F04LogK : Rat) * L2.hi))) = q11EdgeS000G023082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082F04LogValue : QI := ⟨((2124637024851 : Rat) / 549755813888), ((2124637024883 : Rat) / 549755813888)⟩
theorem q11EdgeS000G023082F04LogValue_exact : logI q11EdgeS000G023082F04LogArgument = q11EdgeS000G023082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082F04LogArgument q11EdgeS000G023082F04LogK q11EdgeS000G023082F04LogPositive q11EdgeS000G023082F04LogValue q11EdgeS000G023082F04LogK_exact q11EdgeS000G023082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F04LogArgument = N3.frac (74561860365622459331769880722864483140550361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (74561860365622459331769880722864483140550361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74561860365622459331769880722864483140550360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F04LogPositive.lo = N3.frac (2124637024851) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G023082F04LogPositive.hi = N3.frac (2124637024883) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G023082F04LogValue.lo = N3.frac (2124637024851) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G023082F04LogValue.hi = N3.frac (2124637024883) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124637024851 : Int) * 549755813888 = (2124637024851 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G023082F04LogPositive.lo = q11EdgeS000G023082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124637024883 : Int) * 549755813888 = (2124637024883 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G023082F04LogPositive.hi = q11EdgeS000G023082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082F04AtanMagnitude : Rat := ((8634766806243223274981 : Rat) / 51600071925000000000)
def q11EdgeS000G023082F04AtanReduced : Rat := ((51600071925000000000 : Rat) / 8634766806243223274981)
def q11EdgeS000G023082F04AtanRatio : Rat := ((51600071925000000000 : Rat) / 8634766806243223274981)
def q11EdgeS000G023082F04AtanDown : Rat := ((3285258325 : Rat) / 549755813888)
def q11EdgeS000G023082F04AtanUp : Rat := ((6570516651 : Rat) / 1099511627776)
def q11EdgeS000G023082F04AtanIndex : Nat := 0
theorem q11EdgeS000G023082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082F04AtanArgument = q11EdgeS000G023082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082F04AtanArgument = N3.frac (8634766806243223274981) (51600071925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (0 : Int) * 51600071925000000000 ≤ (8634766806243223274981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8634766806243223274981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082F04AtanMagnitude = N3.frac (8634766806243223274981) (51600071925000000000) := rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8634766806243223274981 : Int) * 51600071925000000000 = (8634766806243223274981 : Int) * 51600071925000000000 := rfl
  have hBridge11 : q11EdgeS000G023082F04AtanArgument = q11EdgeS000G023082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082F04AtanMagnitude = q11EdgeS000G023082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G023082F04AtanMagnitude = N3.frac (8634766806243223274981) (51600071925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (1 : Int) * 51600071925000000000 < (8634766806243223274981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8583166734318223274980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51600071925000000000 * (8634766806243223274981 : Int) = (51600071925000000000 : Int) * 1 * (8634766806243223274981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082F04AtanMagnitude) = N3.frac (51600071925000000000) (8634766806243223274981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082F04AtanReduced = N3.frac (51600071925000000000) (8634766806243223274981) := rfl
  have hInt14 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51600071925000000000 : Int) * 8634766806243223274981 = (51600071925000000000 : Int) * 8634766806243223274981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082F04AtanMagnitude) = q11EdgeS000G023082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082F04AtanIndex_exact : atIdx q11EdgeS000G023082F04AtanReduced = q11EdgeS000G023082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G023082F04AtanReduced = N3.frac (51600071925000000000) (8634766806243223274981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8634766806243223274981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8634766806243223274980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51600071925000000000 : Int) * 8 < (1 : Int) * 8634766806243223274981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8221966230843223274980 rfl
  have hBridge13 : q11EdgeS000G023082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082F04AtanIndex]
theorem q11EdgeS000G023082F04AtanRatio_exact : (q11EdgeS000G023082F04AtanReduced - (q11EdgeS000G023082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082F04AtanReduced * ((q11EdgeS000G023082F04AtanIndex : Rat) / 4)) = q11EdgeS000G023082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G023082F04AtanReduced = N3.frac (51600071925000000000) (8634766806243223274981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51600071925000000000 : Int) * 1 - (0 : Int) * 8634766806243223274981) * (8634766806243223274981 : Int) = (51600071925000000000 : Int) * 8634766806243223274981 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082F04AtanReduced - ((q11EdgeS000G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (51600071925000000000) (8634766806243223274981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51600071925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8634766806243223274981 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082F04AtanReduced * ((q11EdgeS000G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082F04AtanReduced * ((q11EdgeS000G023082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51600071925000000000 : Int) * 1 * (8634766806243223274981 : Int) = (51600071925000000000 : Int) * 8634766806243223274981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F04AtanReduced - ((q11EdgeS000G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F04AtanReduced * ((q11EdgeS000G023082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51600071925000000000) (8634766806243223274981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082F04AtanRatio = N3.frac (51600071925000000000) (8634766806243223274981) := rfl
  have hInt35 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8634766806243223274981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51600071925000000000 : Int) * 8634766806243223274981 = (51600071925000000000 : Int) * 8634766806243223274981 := rfl
  have hBridge38 : ((q11EdgeS000G023082F04AtanReduced - ((q11EdgeS000G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F04AtanReduced * ((q11EdgeS000G023082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082F04AtanDown_exact : rdn q11EdgeS000G023082F04AtanRatio = q11EdgeS000G023082F04AtanDown := by
  have hBridge1 : q11EdgeS000G023082F04AtanRatio = N3.frac (51600071925000000000) (8634766806243223274981) := rfl
  have hInt2 : 0 < (8634766806243223274981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6570516650 : Int) * 8634766806243223274981 ≤ (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6327005310869811066350 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 < ((6570516650 : Int)+1) * 8634766806243223274981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2307761495373412208630 rfl
  have hBridge5 : (rdn q11EdgeS000G023082F04AtanRatio) = N3.frac (6570516650) 1099511627776 := root129_rdn_cert (6570516650 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6570516650 : Int) * 549755813888 = (3285258325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082F04AtanRatio) = q11EdgeS000G023082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082F04AtanUp_exact : rup q11EdgeS000G023082F04AtanRatio = q11EdgeS000G023082F04AtanUp := by
  have hBridge1 : q11EdgeS000G023082F04AtanRatio = N3.frac (51600071925000000000) (8634766806243223274981) := rfl
  have hInt2 : 0 < (8634766806243223274981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6570516651 : Int)-1) * 8634766806243223274981 < (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6327005310869811066349 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 ≤ (6570516651 : Int) * 8634766806243223274981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2307761495373412208631 rfl
  have hBridge5 : (rup q11EdgeS000G023082F04AtanRatio) = N3.frac (6570516651) 1099511627776 := root129_rup_cert (6570516651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F04AtanUp = N3.frac (6570516651) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6570516651 : Int) * 1099511627776 = (6570516651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082F04AtanRatio) = q11EdgeS000G023082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082F04AtanH0 : Rat := ((1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G023082F04AtanH1 : Rat := ((1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G023082F04AtanH2 : Rat := ((19131152882644206067288524347472984283831554317238827961098407139541426637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G023082F04AtanH3 : Rat := ((9042790217357615212298050715482150290172934449039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G023082F04AtanH4 : Rat := ((3324448867639872394191359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G023082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F04AtanP1 : Rat := ((10792922261981805625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G023082F04AtanP2 : Rat := ((116487170953182455694038978535281640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G023082F04AtanP3 : Rat := ((1257236980615883274537010643086863141101358228849853515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G023082F04AtanP4 : Rat := ((13569260996675954423454766801449987272320782881027598639602997290191650390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G023082F04AtanP5 : Rat := ((146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G023082F04AtanP6 : Rat := ((1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G023082F04AtanH6_exact : hsum (-q11EdgeS000G023082F04AtanDown ^ 2) 6 0 = q11EdgeS000G023082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge8 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (-10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082F04AtanH5_exact : hsum (-q11EdgeS000G023082F04AtanDown ^ 2) 5 1 = q11EdgeS000G023082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge8 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (-10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10792922261981805625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH6)) = q11EdgeS000G023082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F04AtanDown ^ 2) 5 0 q11EdgeS000G023082F04AtanH6 q11EdgeS000G023082F04AtanH5 q11EdgeS000G023082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3dca2e0258bb727e : q11EdgeS000G023082F04AtanH4 = N3.frac (3324448867639872394191359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanH4_exact : hsum (-q11EdgeS000G023082F04AtanDown ^ 2) 4 2 = q11EdgeS000G023082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge8 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (-10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F04AtanH4 = N3.frac (3324448867639872394191359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3dca2e0258bb727e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10792922261981805625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-10792922261981805625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH5) = N3.frac (-10792922261981805625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-10792922261981805625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324448867639872394191359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH5)) = N3.frac (3324448867639872394191359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324448867639872394191359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324448867639872394191359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH5)) = q11EdgeS000G023082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F04AtanDown ^ 2) 4 1 q11EdgeS000G023082F04AtanH5 q11EdgeS000G023082F04AtanH4 q11EdgeS000G023082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6acb3bca28bbdb44 : q11EdgeS000G023082F04AtanH3 = N3.frac (9042790217357615212298050715482150290172934449039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanH3_exact : hsum (-q11EdgeS000G023082F04AtanDown ^ 2) 3 3 = q11EdgeS000G023082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge8 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (-10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F04AtanH3 = N3.frac (9042790217357615212298050715482150290172934449039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6acb3bca28bbdb44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F04AtanH4 = N3.frac (3324448867639872394191359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3dca2e0258bb727e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10792922261981805625 : Int) * (3324448867639872394191359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-35880518192370583892740992835841992592594375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH4) = N3.frac (-35880518192370583892740992835841992592594375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-35880518192370583892740992835841992592594375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042790217357615212298050715482150290172934449039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH4)) = N3.frac (9042790217357615212298050715482150290172934449039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042790217357615212298050715482150290172934449039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042790217357615212298050715482150290172934449039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH4)) = q11EdgeS000G023082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F04AtanDown ^ 2) 3 2 q11EdgeS000G023082F04AtanH4 q11EdgeS000G023082F04AtanH3 q11EdgeS000G023082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_16aaf21e77042d3c : q11EdgeS000G023082F04AtanH2 = N3.frac (19131152882644206067288524347472984283831554317238827961098407139541426637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanH2_exact : hsum (-q11EdgeS000G023082F04AtanDown ^ 2) 2 4 = q11EdgeS000G023082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge8 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (-10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F04AtanH2 = N3.frac (19131152882644206067288524347472984283831554317238827961098407139541426637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_16aaf21e77042d3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F04AtanH3 = N3.frac (9042790217357615212298050715482150290172934449039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6acb3bca28bbdb44
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10792922261981805625 : Int) * (9042790217357615212298050715482150290172934449039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-97598131847350296123780551786054072583950723496713962422001766044375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH3) = N3.frac (-97598131847350296123780551786054072583950723496713962422001766044375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-97598131847350296123780551786054072583950723496713962422001766044375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131152882644206067288524347472984283831554317238827961098407139541426637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH3)) = N3.frac (19131152882644206067288524347472984283831554317238827961098407139541426637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131152882644206067288524347472984283831554317238827961098407139541426637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131152882644206067288524347472984283831554317238827961098407139541426637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH3)) = q11EdgeS000G023082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F04AtanDown ^ 2) 2 3 q11EdgeS000G023082F04AtanH3 q11EdgeS000G023082F04AtanH2 q11EdgeS000G023082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14be1f48386add6d : q11EdgeS000G023082F04AtanH1 = N3.frac (1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanH1_exact : hsum (-q11EdgeS000G023082F04AtanDown ^ 2) 1 5 = q11EdgeS000G023082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge8 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (-10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F04AtanH1 = N3.frac (1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14be1f48386add6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F04AtanH2 = N3.frac (19131152882644206067288524347472984283831554317238827961098407139541426637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_16aaf21e77042d3c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10792922261981805625 : Int) * (19131152882644206067288524347472984283831554317238827961098407139541426637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-41296209168893609143844924946040934575073431094032003787209271237722338838063519769946286625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH2) = N3.frac (-41296209168893609143844924946040934575073431094032003787209271237722338838063519769946286625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-41296209168893609143844924946040934575073431094032003787209271237722338838063519769946286625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH2)) = N3.frac (1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH2)) = q11EdgeS000G023082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F04AtanDown ^ 2) 1 4 q11EdgeS000G023082F04AtanH2 q11EdgeS000G023082F04AtanH1 q11EdgeS000G023082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a8b36ca62e0cff6 : q11EdgeS000G023082F04AtanH0 = N3.frac (1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanH0_exact : hsum (-q11EdgeS000G023082F04AtanDown ^ 2) 0 6 = q11EdgeS000G023082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge8 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (-10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F04AtanH0 = N3.frac (1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a8b36ca62e0cff6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F04AtanH1 = N3.frac (1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14be1f48386add6d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10792922261981805625 : Int) * (1927353255735089813551989022751485749976459085414166865878113616537093358346036807790012249347551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-20801773860526363035362376493307690074220867175356493119146478248218165152633402084296481053791143758961139151774375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH1) = N3.frac (-20801773860526363035362376493307690074220867175356493119146478248218165152633402084296481053791143758961139151774375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-20801773860526363035362376493307690074220867175356493119146478248218165152633402084296481053791143758961139151774375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH1)) = N3.frac (1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F04AtanDown ^ 2)) * q11EdgeS000G023082F04AtanH1)) = q11EdgeS000G023082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F04AtanDown ^ 2) 0 5 q11EdgeS000G023082F04AtanH1 q11EdgeS000G023082F04AtanH0 q11EdgeS000G023082F04AtanH1_exact hBridge33
theorem q11EdgeS000G023082F04AtanP0_exact : (q11EdgeS000G023082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_15a2728f0dfcecbd : q11EdgeS000G023082F04AtanP1 = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanP1_exact : (q11EdgeS000G023082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G023082F04AtanP1 = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_15a2728f0dfcecbd
  have hBridge2 : q11EdgeS000G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge10 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10792922261981805625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F04AtanP0 * (q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10792922261981805625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (10792922261981805625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F04AtanP0 * (q11EdgeS000G023082F04AtanDown ^ 2)) = q11EdgeS000G023082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04AtanDown ^ 2) 0 q11EdgeS000G023082F04AtanP0 q11EdgeS000G023082F04AtanP1 q11EdgeS000G023082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1fc645a3b4508060 : q11EdgeS000G023082F04AtanP2 = N3.frac (116487170953182455694038978535281640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanP2_exact : (q11EdgeS000G023082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G023082F04AtanP2 = N3.frac (116487170953182455694038978535281640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1fc645a3b4508060
  have hBridge2 : q11EdgeS000G023082F04AtanP1 = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_15a2728f0dfcecbd
  have hBridge3 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge10 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10792922261981805625 : Int) * (10792922261981805625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (116487170953182455694038978535281640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F04AtanP1 * (q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (116487170953182455694038978535281640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116487170953182455694038978535281640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (116487170953182455694038978535281640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F04AtanP1 * (q11EdgeS000G023082F04AtanDown ^ 2)) = q11EdgeS000G023082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04AtanDown ^ 2) 1 q11EdgeS000G023082F04AtanP1 q11EdgeS000G023082F04AtanP2 q11EdgeS000G023082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4b8a7ca5c59c71b : q11EdgeS000G023082F04AtanP3 = N3.frac (1257236980615883274537010643086863141101358228849853515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanP3_exact : (q11EdgeS000G023082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G023082F04AtanP3 = N3.frac (1257236980615883274537010643086863141101358228849853515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a4b8a7ca5c59c71b
  have hBridge2 : q11EdgeS000G023082F04AtanP2 = N3.frac (116487170953182455694038978535281640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1fc645a3b4508060
  have hBridge3 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge10 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116487170953182455694038978535281640625 : Int) * (10792922261981805625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1257236980615883274537010643086863141101358228849853515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F04AtanP2 * (q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (1257236980615883274537010643086863141101358228849853515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1257236980615883274537010643086863141101358228849853515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1257236980615883274537010643086863141101358228849853515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F04AtanP2 * (q11EdgeS000G023082F04AtanDown ^ 2)) = q11EdgeS000G023082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04AtanDown ^ 2) 2 q11EdgeS000G023082F04AtanP2 q11EdgeS000G023082F04AtanP3 q11EdgeS000G023082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dc8b38285356a54a : q11EdgeS000G023082F04AtanP4 = N3.frac (13569260996675954423454766801449987272320782881027598639602997290191650390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanP4_exact : (q11EdgeS000G023082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G023082F04AtanP4 = N3.frac (13569260996675954423454766801449987272320782881027598639602997290191650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc8b38285356a54a
  have hBridge2 : q11EdgeS000G023082F04AtanP3 = N3.frac (1257236980615883274537010643086863141101358228849853515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a4b8a7ca5c59c71b
  have hBridge3 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge10 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1257236980615883274537010643086863141101358228849853515625 : Int) * (10792922261981805625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13569260996675954423454766801449987272320782881027598639602997290191650390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F04AtanP3 * (q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (13569260996675954423454766801449987272320782881027598639602997290191650390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13569260996675954423454766801449987272320782881027598639602997290191650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13569260996675954423454766801449987272320782881027598639602997290191650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F04AtanP3 * (q11EdgeS000G023082F04AtanDown ^ 2)) = q11EdgeS000G023082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04AtanDown ^ 2) 3 q11EdgeS000G023082F04AtanP3 q11EdgeS000G023082F04AtanP4 q11EdgeS000G023082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_023c12e6563b14b4 : q11EdgeS000G023082F04AtanP5 = N3.frac (146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanP5_exact : (q11EdgeS000G023082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G023082F04AtanP5 = N3.frac (146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_023c12e6563b14b4
  have hBridge2 : q11EdgeS000G023082F04AtanP4 = N3.frac (13569260996675954423454766801449987272320782881027598639602997290191650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc8b38285356a54a
  have hBridge3 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge10 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13569260996675954423454766801449987272320782881027598639602997290191650390625 : Int) * (10792922261981805625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F04AtanP4 * (q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F04AtanP4 * (q11EdgeS000G023082F04AtanDown ^ 2)) = q11EdgeS000G023082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04AtanDown ^ 2) 4 q11EdgeS000G023082F04AtanP4 q11EdgeS000G023082F04AtanP5 q11EdgeS000G023082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e182e15ebbfbf75 : q11EdgeS000G023082F04AtanP6 = N3.frac (1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanP6_exact : (q11EdgeS000G023082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G023082F04AtanP6 = N3.frac (1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8e182e15ebbfbf75
  have hBridge2 : q11EdgeS000G023082F04AtanP5 = N3.frac (146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_023c12e6563b14b4
  have hBridge3 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3285258325 : Int) * (3285258325 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10792922261981805625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F04AtanDown ^ 2) = (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanDown) := pow_two q11EdgeS000G023082F04AtanDown
  have hBridge10 : (q11EdgeS000G023082F04AtanDown ^ 2) = N3.frac (10792922261981805625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146451979089665332273955931493124856688324502349733435349741107780236710963675827884674072265625 : Int) * (10792922261981805625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F04AtanP5 * (q11EdgeS000G023082F04AtanDown ^ 2)) = N3.frac (1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F04AtanP5 * (q11EdgeS000G023082F04AtanDown ^ 2)) = q11EdgeS000G023082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F04AtanDown ^ 2) 5 q11EdgeS000G023082F04AtanP5 q11EdgeS000G023082F04AtanP6 q11EdgeS000G023082F04AtanP5_exact hBridge19
def q11EdgeS000G023082F04AtanSeries : QI := ⟨((22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Rat) / (9009 * 2 ^ 507)), ((22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G023082F04AtanShifted : QI := ⟨((22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Rat) / (9009 * 2 ^ 507)), ((22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G023082F04AtanPositive : QI := ⟨((563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G023082F04AtanValue : QI := ⟨((860269193869 : Rat) / 549755813888), ((430134596935 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_05680ca8350bf25d : q11EdgeS000G023082F04AtanSeries.lo = N3.frac (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa1d2f505a95448d : q11EdgeS000G023082F04AtanSeries.hi = N3.frac (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanSeries_exact : atser q11EdgeS000G023082F04AtanRatio = q11EdgeS000G023082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082F04AtanRatio q11EdgeS000G023082F04AtanDown q11EdgeS000G023082F04AtanUp q11EdgeS000G023082F04AtanH0 q11EdgeS000G023082F04AtanP6 q11EdgeS000G023082F04AtanSeries
    q11EdgeS000G023082F04AtanDown_exact q11EdgeS000G023082F04AtanUp_exact q11EdgeS000G023082F04AtanH0_exact q11EdgeS000G023082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F04AtanDown = N3.frac (3285258325) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082F04AtanUp = N3.frac (6570516651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082F04AtanH0 = N3.frac (1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a8b36ca62e0cff6
  have hBridge7 : q11EdgeS000G023082F04AtanP6 = N3.frac (1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8e182e15ebbfbf75
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3285258325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3285258325 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3285258325 : Int) * (1747536977048627415659964624145076251792822375256508134123723562586858033844291651635361240455601987357296603486936128857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (5741110402094337147120134150678107763962165883557717358060179413987133891280090902263070379589093221852103416099680946070731984525 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanH0) = N3.frac (5741110402094337147120134150678107763962165883557717358060179413987133891280090902263070379589093221852103416099680946070731984525) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3285258325 : Int) * (1580644825428142856602156526139202208745916893326100670034519126825066755521647271819739433778891623020172119140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5192826571605978008941515940451894165140911283557709166018981998773781377258231417459336874152889913799782097339630126953125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanP6) = N3.frac (5192826571605978008941515940451894165140911283557709166018981998773781377258231417459336874152889913799782097339630126953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5192826571605978008941515940451894165140911283557709166018981998773781377258231417459336874152889913799782097339630126953125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5192826571605978008941515940451894165140911283557709166018981998773781377258231417459336874152889913799782097339630126953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanP6) / (13 : Rat)) = N3.frac (5192826571605978008941515940451894165140911283557709166018981998773781377258231417459336874152889913799782097339630126953125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5741110402094337147120134150678107763962165883557717358060179413987133891280090902263070379589093221852103416099680946070731984525 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5192826571605978008941515940451894165140911283557709166018981998773781377258231417459336874152889913799782097339630126953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanH0) - ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanP6) / (13 : Rat))) = N3.frac (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5741110402094337147120134150678107763962165883557717358060179413987133891280090902263070379589093221852103416099680946070731984525 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5192826571605978008941515940451894165140911283557709166018981998773781377258231417459336874152889913799782097339630126953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22556873944637401847337003172362770797624008505244583182943144249118039195993144798642021883785527307296908182518745162693837419730189804363500655303776425 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanH0) + ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanP6) / (13 : Rat))) = N3.frac (22556873944637401847337003172362770797624008505244583182943144249118039195993144798642021883785527307296908182518745162693837419730189804363500655303776425) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6570516651 : Int) * 549755813888 - (3285258325 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G023082F04AtanUp - q11EdgeS000G023082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((22556873944637401847337003172362770797624008505244583182943144249118039195993144798642021883785527307296908182518745162693837419730189804363500655303776425 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanH0) + ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F04AtanUp - q11EdgeS000G023082F04AtanDown)) = N3.frac (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082F04AtanSeries.lo = N3.frac (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05680ca8350bf25d
  have hBridge52 : q11EdgeS000G023082F04AtanSeries.hi = N3.frac (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa1d2f505a95448d
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanH0) - ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanP6) / (13 : Rat))) = q11EdgeS000G023082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanH0) + ((q11EdgeS000G023082F04AtanDown * q11EdgeS000G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F04AtanUp - q11EdgeS000G023082F04AtanDown)) = q11EdgeS000G023082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8c53f48e471b80e : q11EdgeS000G023082F04AtanShifted.lo = N3.frac (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27d42e114f620dad : q11EdgeS000G023082F04AtanShifted.hi = N3.frac (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanShifted_exact : atanS q11EdgeS000G023082F04AtanReduced = q11EdgeS000G023082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082F04AtanReduced q11EdgeS000G023082F04AtanRatio q11EdgeS000G023082F04AtanIndex q11EdgeS000G023082F04AtanSeries q11EdgeS000G023082F04AtanShifted
    q11EdgeS000G023082F04AtanIndex_exact q11EdgeS000G023082F04AtanRatio_exact q11EdgeS000G023082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F04AtanSeries.lo = N3.frac (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05680ca8350bf25d
  have hBridge5 : q11EdgeS000G023082F04AtanSeries.hi = N3.frac (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa1d2f505a95448d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082F04AtanSeries.lo) = N3.frac (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082F04AtanSeries.hi) = N3.frac (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082F04AtanShifted.lo = N3.frac (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8c53f48e471b80e
  have hBridge17 : q11EdgeS000G023082F04AtanShifted.hi = N3.frac (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27d42e114f620dad
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082F04AtanSeries.lo) = q11EdgeS000G023082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082F04AtanSeries.hi) = q11EdgeS000G023082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e0c03db5ad0ce480 : q11EdgeS000G023082F04AtanPositive.lo = N3.frac (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_445524b5754daa14 : q11EdgeS000G023082F04AtanPositive.hi = N3.frac (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F04AtanPositive_exact : atanP q11EdgeS000G023082F04AtanMagnitude = q11EdgeS000G023082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082F04AtanMagnitude q11EdgeS000G023082F04AtanReduced q11EdgeS000G023082F04AtanShifted q11EdgeS000G023082F04AtanPositive
    q11EdgeS000G023082F04AtanReduced_exact q11EdgeS000G023082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F04AtanMagnitude = N3.frac (8634766806243223274981) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (1 : Int) * 51600071925000000000 < (8634766806243223274981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8583166734318223274980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082F04AtanShifted.lo = N3.frac (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8c53f48e471b80e
  have hBridge24 : q11EdgeS000G023082F04AtanShifted.hi = N3.frac (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27d42e114f620dad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (22556873948070486892478210937562576637859193472101165295646846043318496355327248069519373992142929368148836791915581200593343311535010460234436710275012777 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F04AtanShifted.hi) = N3.frac (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (22556873944637401847337003165165513169378122984851642089476818936232736156982159894539712833485066318416999437920104255117931999203691817450773299346745175 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F04AtanShifted.lo) = N3.frac (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082F04AtanPositive.lo = N3.frac (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0c03db5ad0ce480
  have hBridge46 : q11EdgeS000G023082F04AtanPositive.hi = N3.frac (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_445524b5754daa14
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F04AtanShifted.hi) = q11EdgeS000G023082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F04AtanShifted.lo) = q11EdgeS000G023082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082F04AtanValue_exact : atanI q11EdgeS000G023082F04AtanArgument = q11EdgeS000G023082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082F04AtanArgument q11EdgeS000G023082F04AtanMagnitude q11EdgeS000G023082F04AtanPositive q11EdgeS000G023082F04AtanValue
    q11EdgeS000G023082F04AtanMagnitude_exact q11EdgeS000G023082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F04AtanArgument = N3.frac (8634766806243223274981) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (0 : Int) * 51600071925000000000 ≤ (8634766806243223274981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8634766806243223274981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F04AtanPositive.lo = N3.frac (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0c03db5ad0ce480
  have hBridge10 : q11EdgeS000G023082F04AtanPositive.hi = N3.frac (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_445524b5754daa14
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720538387738 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 327592789686799984974666108285679339310692740694853799812433262479376619563031604768267698483421236699655550085610876985552323831817398558000272924437585742201263275114496 rfl
  have hInt13 : (563312016347676918714580703525159781297309456529090121605265181501853131782146108150318503248122046719783824030259591194956334671607628437422192470192948620198453850882471 : Int) * 1099511627776 < ((1720538387738 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32392268742598722385549052587365591869968003846185881443120594151215047573317431669029423852565952653034124442040352014960838573234865919751639979037614257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G023082F04AtanPositive.lo) = N3.frac (1720538387738) 1099511627776 := root129_rdn_cert (1720538387738 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720538387740 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 327592791665838773573086483277937322419424288517279316748548444286285951965111759496396784625303629564291409661136936227378872746123222234462584735876927210190240871350271 rfl
  have hInt17 : (563312016348004323219739584941841101718235390282449937326210029862914134650698914071252572457851821138738253725534371668532852512966446434191693956020420521696405309931097 : Int) * 1099511627776 ≤ (1720538387740 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32392266763559933787128677595107608761236456023760364507005412344305715171237276940900337710683559788398264866514292773134289658929042243289328167598272789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G023082F04AtanPositive.hi) = N3.frac (1720538387740) 1099511627776 := root129_rup_cert (1720538387740 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082F04AtanValue.lo = N3.frac (860269193869) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G023082F04AtanValue.hi = N3.frac (430134596935) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720538387738 : Int) * 549755813888 = (860269193869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082F04AtanPositive.lo) = q11EdgeS000G023082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720538387740 : Int) * 274877906944 = (430134596935 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082F04AtanPositive.hi) = q11EdgeS000G023082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082F04 : EV := ⟨⟨((7150075544327 : Rat) / 1099511627776), ((7150075544549 : Rat) / 1099511627776)⟩, ⟨((2124637024851 : Rat) / 1099511627776), ((2124637024883 : Rat) / 1099511627776)⟩, ⟨((860269193869 : Rat) / 549755813888), ((430134596935 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G023082F04AtU_exact : edge q11EdgeS000G023082F04U q11EdgeS000G023082Y = q11EdgeS000G023082F04 := by
  refine q11Edge082_exact q11EdgeS000G023082F04U q11EdgeS000G023082Y q11EdgeS000G023082F04LogArgument q11EdgeS000G023082F04AtanArgument q11EdgeS000G023082F04LogValue q11EdgeS000G023082F04AtanValue q11EdgeS000G023082F04
    q11EdgeS000G023082F04LogArgument_exact q11EdgeS000G023082F04AtanArgument_exact q11EdgeS000G023082F04LogValue_exact q11EdgeS000G023082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F04U = N3.frac (8634766806243223274981) (1250406181029753845000) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (1250406181029753845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250406181029753844999 rfl
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (8634766806243223274981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8634766806243223274981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082F04LogValue.lo = N3.frac (2124637024851) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G023082F04LogValue.hi = N3.frac (2124637024883) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124637024851 : Int) * (1099511627776 : Int) = (2124637024851 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.lo) = N3.frac (2124637024851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124637024883 : Int) * (1099511627776 : Int) = (2124637024883 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.hi) = N3.frac (2124637024883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082F04AtanValue.lo = N3.frac (860269193869) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G023082F04AtanValue.hi = N3.frac (430134596935) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124637024851 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025125397075 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025125397075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (54993445419407855280181791948800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8634766806243223274981 : Int) * (1025125397075 : Int) * (54993445419407855280181791948800 : Int) = (354068750036004553951711181523223 : Int) * 1250406181029753845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.lo) - (1 : Rat))) = N3.frac (354068750036004553951711181523223) (54993445419407855280181791948800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (860269193869 : Int) * (2148181461695619346882101248 : Int) = (138718600870319278211953125 : Int) * 250081236205950769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082F04AtanValue.lo) = N3.frac (138718600870319278211953125) (2148181461695619346882101248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (54993445419407855280181791948800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (54993445419407855280181791948800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((354068750036004553951711181523223 : Int) * 2148181461695619346882101248 + (138718600870319278211953125 : Int) * 54993445419407855280181791948800) * (54993445419407855280181791948800 : Int) = (357619946218284727473937181523223 : Int) * 54993445419407855280181791948800 * 2148181461695619346882101248 := rfl
  have hBridge57 : ((q11EdgeS000G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F04AtanValue.lo)) = N3.frac (357619946218284727473937181523223) (54993445419407855280181791948800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124637024883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025125397107 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025125397107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8634766806243223274981 : Int) * (1025125397107 : Int) * (1374836135485196382004544798720000 : Int) = (8851718751176426386592562682879967 : Int) * 1250406181029753845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.hi) - (1 : Rat))) = N3.frac (8851718751176426386592562682879967) (1374836135485196382004544798720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074090730847809673441050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (430134596935 : Int) * (1074090730847809673441050624 : Int) = (69359300435240264218359375 : Int) * 250081236205950769 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082F04AtanValue.hi) = N3.frac (69359300435240264218359375) (1074090730847809673441050624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074090730847809673441050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8851718751176426386592562682879967 : Int) * 1074090730847809673441050624 + (69359300435240264218359375 : Int) * 1374836135485196382004544798720000) * (1374836135485196382004544798720000 : Int) = (8940498655733533924792062682879967 : Int) * 1374836135485196382004544798720000 * 1074090730847809673441050624 := rfl
  have hBridge77 : ((q11EdgeS000G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F04AtanValue.hi)) = N3.frac (8940498655733533924792062682879967) (1374836135485196382004544798720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (54993445419407855280181791948800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7150075544327 : Int) * 54993445419407855280181791948800 ≤ (357619946218284727473937181523223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42030467043751908338085761384448 rfl
  have hInt80 : (357619946218284727473937181523223 : Int) * 1099511627776 < ((7150075544327 : Int)+1) * 54993445419407855280181791948800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12962978375655946942096030564351 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F04AtanValue.lo))) = N3.frac (7150075544327) 1099511627776 := root129_rdn_cert (7150075544327 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374836135485196382004544798720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7150075544549 : Int)-1) * 1374836135485196382004544798720000 < (8940498655733533924792062682879967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134293703173723259213150412603391 rfl
  have hInt84 : (8940498655733533924792062682879967 : Int) * 1099511627776 ≤ (7150075544549 : Int) * 1374836135485196382004544798720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240542432311473122791394386116608 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F04AtanValue.hi))) = N3.frac (7150075544549) 1099511627776 := root129_rup_cert (7150075544549 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082F04.g.lo = N3.frac (7150075544327) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7150075544327 : Int) * 1099511627776 = (7150075544327 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F04AtanValue.lo))) = q11EdgeS000G023082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082F04.g.hi = N3.frac (7150075544549) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7150075544549 : Int) * 1099511627776 = (7150075544549 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F04AtanValue.hi))) = q11EdgeS000G023082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082F04.l.lo = N3.frac (2124637024851) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124637024851 : Int) * 1099511627776 = (2124637024851 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.lo) = q11EdgeS000G023082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082F04.l.hi = N3.frac (2124637024883) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124637024883 : Int) * 1099511627776 = (2124637024883 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F04LogValue.hi) = q11EdgeS000G023082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082F04.a.lo = N3.frac (860269193869) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860269193869 : Int) * 549755813888 = (860269193869 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G023082F04AtanValue.lo = q11EdgeS000G023082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082F04.a.hi = N3.frac (430134596935) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430134596935 : Int) * 274877906944 = (430134596935 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G023082F04AtanValue.hi = q11EdgeS000G023082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082F04_exact : edge (q11EdgeS000G023082X + frequencyEdge 4) q11EdgeS000G023082Y = q11EdgeS000G023082F04 := by
  rw [q11EdgeS000G023082F04U_exact]
  exact q11EdgeS000G023082F04AtU_exact

end Li2Lean.P0.Q11Data
end
