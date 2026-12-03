/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G017.Coordinates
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
def q11EdgeS001G017082P04U : Rat := ((2068308568308134066539 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082P04LogArgument : Rat := ((4293858019439067986301163215265860879438521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082P04AtanArgument : Rat := ((2068308568308134066539 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082P04U_exact : q11EdgeS001G017082X - pinnedEdge 4 = q11EdgeS001G017082P04U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (24 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (2068308568308134066539 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 4) = N3.frac (2068308568308134066539) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P04U = N3.frac (2068308568308134066539) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2068308568308134066539 : Int) * 1252434383128044805000 = (2068308568308134066539 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 4) = q11EdgeS001G017082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P04LogArgument_exact : q11EdgeS001G017082P04U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P04LogArgument := by
  have hBridge1 : q11EdgeS001G017082P04U = N3.frac (2068308568308134066539) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2068308568308134066539 : Int) * (2068308568308134066539 : Int) * (1568591884041326121709456102087488025000000 : Int) = (4277900333736843283925538215265860879438521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082P04U * q11EdgeS001G017082P04U) = N3.frac (4277900333736843283925538215265860879438521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04U ^ 2) = (q11EdgeS001G017082P04U * q11EdgeS001G017082P04U) := pow_two q11EdgeS001G017082P04U
  have hBridge8 : (q11EdgeS001G017082P04U ^ 2) = N3.frac (4277900333736843283925538215265860879438521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4277900333736843283925538215265860879438521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (4293858019439067986301163215265860879438521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P04U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (4293858019439067986301163215265860879438521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P04LogArgument = N3.frac (4293858019439067986301163215265860879438521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4293858019439067986301163215265860879438521 : Int) * 1568591884041326121709456102087488025000000 = (4293858019439067986301163215265860879438521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082P04U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P04AtanArgument_exact : q11EdgeS001G017082P04U / q11EdgeS001G017082Y = q11EdgeS001G017082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P04U = N3.frac (2068308568308134066539) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2068308568308134066539 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (2068308568308134066539 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P04U / q11EdgeS001G017082Y) = N3.frac (2068308568308134066539) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P04AtanArgument = N3.frac (2068308568308134066539) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2068308568308134066539 : Int) * 126323733725000000000 = (2068308568308134066539 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P04U / q11EdgeS001G017082Y) = q11EdgeS001G017082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P04LogK : Int := 2
def q11EdgeS001G017082P04LogDown : Rat := ((376224917745 : Rat) / 549755813888)
def q11EdgeS001G017082P04LogUp : Rat := ((752449835491 : Rat) / 1099511627776)
def q11EdgeS001G017082P04LogY : Rat := ((-173530896143 : Rat) / 925980731633)
theorem q11EdgeS001G017082P04LogK_exact : logRed q11EdgeS001G017082P04LogArgument = q11EdgeS001G017082P04LogK := by
  have hBridge1 : q11EdgeS001G017082P04LogArgument = N3.frac (4293858019439067986301163215265860879438521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-106718704920362841403077079783539717896119 : Int) * 4293858019439067986301163215265860879438521 + (292131415193768050503840404767030092992805 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P04LogArgument.num = (4293858019439067986301163215265860879438521 : Int) ∧ q11EdgeS001G017082P04LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (-106718704920362841403077079783539717896119) (292131415193768050503840404767030092992805) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4293858019439067986301163215265860879438521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4293858019439067986301163215265860879438521 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4293858019439067986301163215265860879438521 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3137183768082652243418912204174976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4293858019439067986301163215265860879438521 : Int) * 1 * (3137183768082652243418912204174976050000000 : Int) = (4293858019439067986301163215265860879438521 : Int) * 1568591884041326121709456102087488025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P04LogArgument / pow2z (1 : Int)) = N3.frac (4293858019439067986301163215265860879438521) (3137183768082652243418912204174976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3137183768082652243418912204174976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3137183768082652243418912204174976049999999 rfl
  have hInt41 : (4 : Int) * 3137183768082652243418912204174976050000000 < (4293858019439067986301163215265860879438521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332838985986594985227840829097678438315562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G017082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4293858019439067986301163215265860879438521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G017082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G017082P04LogDown_exact : rdn (q11EdgeS001G017082P04LogArgument / pow2z q11EdgeS001G017082P04LogK) = q11EdgeS001G017082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogArgument = N3.frac (4293858019439067986301163215265860879438521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6274367536165304486837824408349952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4293858019439067986301163215265860879438521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (4293858019439067986301163215265860879438521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P04LogArgument / pow2z q11EdgeS001G017082P04LogK) = N3.frac (4293858019439067986301163215265860879438521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6274367536165304486837824408349952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752449835490 : Int) * 6274367536165304486837824408349952100000000 ≤ (4293858019439067986301163215265860879438521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1101105499442589806792548159027084627959296 rfl
  have hInt18 : (4293858019439067986301163215265860879438521 : Int) * 1099511627776 < ((752449835490 : Int)+1) * 6274367536165304486837824408349952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5173262036722714680045276249322867472040703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P04LogArgument / pow2z q11EdgeS001G017082P04LogK)) = N3.frac (752449835490) 1099511627776 := root129_rdn_cert (752449835490 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P04LogDown = N3.frac (376224917745) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752449835490 : Int) * 549755813888 = (376224917745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P04LogArgument / pow2z q11EdgeS001G017082P04LogK)) = q11EdgeS001G017082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P04LogUp_exact : rup (q11EdgeS001G017082P04LogArgument / pow2z q11EdgeS001G017082P04LogK) = q11EdgeS001G017082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogArgument = N3.frac (4293858019439067986301163215265860879438521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6274367536165304486837824408349952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4293858019439067986301163215265860879438521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (4293858019439067986301163215265860879438521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P04LogArgument / pow2z q11EdgeS001G017082P04LogK) = N3.frac (4293858019439067986301163215265860879438521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6274367536165304486837824408349952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752449835491 : Int)-1) * 6274367536165304486837824408349952100000000 < (4293858019439067986301163215265860879438521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1101105499442589806792548159027084627959295 rfl
  have hInt18 : (4293858019439067986301163215265860879438521 : Int) * 1099511627776 ≤ (752449835491 : Int) * 6274367536165304486837824408349952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5173262036722714680045276249322867472040704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P04LogArgument / pow2z q11EdgeS001G017082P04LogK)) = N3.frac (752449835491) 1099511627776 := root129_rup_cert (752449835491 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P04LogUp = N3.frac (752449835491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752449835491 : Int) * 1099511627776 = (752449835491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P04LogArgument / pow2z q11EdgeS001G017082P04LogK)) = q11EdgeS001G017082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P04LogY_exact : logCoordinate q11EdgeS001G017082P04LogDown = q11EdgeS001G017082P04LogY := by
  have hBridge1 : q11EdgeS001G017082P04LogDown = N3.frac (376224917745) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376224917745 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173530896143 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P04LogDown - (1 : Rat)) = N3.frac (-173530896143) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376224917745 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (925980731633 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P04LogDown + (1 : Rat)) = N3.frac (925980731633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173530896143 : Int) * 549755813888 * (925980731633 : Int) = (-173530896143 : Int) * 549755813888 * (925980731633 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P04LogDown - (1 : Rat)) / (q11EdgeS001G017082P04LogDown + (1 : Rat))) = N3.frac (-173530896143) (925980731633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P04LogDown = ((q11EdgeS001G017082P04LogDown - (1 : Rat)) / (q11EdgeS001G017082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P04LogDown = N3.frac (-173530896143) (925980731633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt23 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173530896143 : Int) * 925980731633 = (-173530896143 : Int) * 925980731633 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P04LogDown = q11EdgeS001G017082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P04LogH0 : Rat := ((147738340272868384644936088888738129297109041107933341117453717714741998856084531423141673055255972812757846078650562270532 : Rat) / 145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435)
def q11EdgeS001G017082P04LogH1 : Rat := ((57981874209931199436553150040013610771031807242869186190208344244266610358783791757120821311967753 : Rat) / 170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915)
def q11EdgeS001G017082P04LogH2 : Rat := ((40739045883546621564625043555796725959661535822918081948732699081448465952 : Rat) / 198573939604685280199386505380047634958141777472351790676357304678678942235)
def q11EdgeS001G017082P04LogH3 : Rat := ((6802769022334797571204926403861212579329285485549 : Rat) / 46317845347016462854213983109798970344951906551423)
def q11EdgeS001G017082P04LogH4 : Rat := ((882078201468834500527420 : Rat) / 7716962838200273701620201)
def q11EdgeS001G017082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P04LogP1 : Rat := ((30112971916192652276449 : Rat) / 857440315355585966846689)
def q11EdgeS001G017082P04LogP2 : Rat := ((906791077625407376236561525312188981920049601 : Rat) / 735203894397086711971650525552364608650030262721)
def q11EdgeS001G017082P04LogP3 : Rat := ((27306174254387963654038999584445039749238726335014198774547644146849 : Rat) / 630393459062492953013925413904913126851243738007466002147166046598980769)
def q11EdgeS001G017082P04LogP4 : Rat := ((822270058461047585913726050880305237957699350423909307902384635808680106657784430300259201 : Rat) / 540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841)
def q11EdgeS001G017082P04LogP5 : Rat := ((24760995177963616333178002900095813937545743339799153107221400108861986465977891196995407058737652623667407857249 : Rat) / 463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449)
def q11EdgeS001G017082P04LogP6 : Rat := ((745627152411000062798965502926234979115911329631999672364824345260908835681985645203457185568760698547123581964076977637829969076628801 : Rat) / 397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361)
theorem q11EdgeS001G017082P04LogH6_exact : hsum (q11EdgeS001G017082P04LogY ^ 2) 6 0 = q11EdgeS001G017082P04LogH6 := by
  have hBridge1 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt2 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge6 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge8 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P04LogH5_exact : hsum (q11EdgeS001G017082P04LogY ^ 2) 5 1 = q11EdgeS001G017082P04LogH5 := by
  have hBridge1 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt2 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge6 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge8 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30112971916192652276449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857440315355585966846689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH6)) = q11EdgeS001G017082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 5 0 q11EdgeS001G017082P04LogH6 q11EdgeS001G017082P04LogH5 q11EdgeS001G017082P04LogH6_exact hBridge32
theorem q11EdgeS001G017082P04LogH4_exact : hsum (q11EdgeS001G017082P04LogY ^ 2) 4 2 = q11EdgeS001G017082P04LogH4 := by
  have hBridge1 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt2 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge6 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge8 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogH4 = N3.frac (882078201468834500527420) (7716962838200273701620201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30112971916192652276449 : Int) * (1 : Int) * (857440315355585966846689 : Int) = (2737542901472059297859 : Int) * 857440315355585966846689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH5) = N3.frac (2737542901472059297859) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7716962838200273701620201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 857440315355585966846689 + (2737542901472059297859 : Int) * 9) * (7716962838200273701620201 : Int) = (882078201468834500527420 : Int) * 9 * 857440315355585966846689 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH5)) = N3.frac (882078201468834500527420) (7716962838200273701620201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7716962838200273701620201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7716962838200273701620201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (882078201468834500527420 : Int) * 7716962838200273701620201 = (882078201468834500527420 : Int) * 7716962838200273701620201 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH5)) = q11EdgeS001G017082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 4 1 q11EdgeS001G017082P04LogH5 q11EdgeS001G017082P04LogH4 q11EdgeS001G017082P04LogH5_exact hBridge32
theorem q11EdgeS001G017082P04LogH3_exact : hsum (q11EdgeS001G017082P04LogY ^ 2) 3 3 = q11EdgeS001G017082P04LogH3 := by
  have hBridge1 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt2 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge6 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge8 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogH3 = N3.frac (6802769022334797571204926403861212579329285485549) (46317845347016462854213983109798970344951906551423) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P04LogH4 = N3.frac (882078201468834500527420) (7716962838200273701620201) := rfl
  have hInt19 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7716962838200273701620201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6616835049573780407744854729971281477850272364489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30112971916192652276449 : Int) * (882078201468834500527420 : Int) * (6616835049573780407744854729971281477850272364489 : Int) = (26561996108716737637153096269990157354144731580 : Int) * 857440315355585966846689 * 7716962838200273701620201 := rfl
  have hBridge23 : ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH4) = N3.frac (26561996108716737637153096269990157354144731580) (6616835049573780407744854729971281477850272364489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6616835049573780407744854729971281477850272364489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46317845347016462854213983109798970344951906551423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6616835049573780407744854729971281477850272364489 + (26561996108716737637153096269990157354144731580 : Int) * 7) * (46317845347016462854213983109798970344951906551423 : Int) = (6802769022334797571204926403861212579329285485549 : Int) * 7 * 6616835049573780407744854729971281477850272364489 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH4)) = N3.frac (6802769022334797571204926403861212579329285485549) (46317845347016462854213983109798970344951906551423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46317845347016462854213983109798970344951906551423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46317845347016462854213983109798970344951906551423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6802769022334797571204926403861212579329285485549 : Int) * 46317845347016462854213983109798970344951906551423 = (6802769022334797571204926403861212579329285485549 : Int) * 46317845347016462854213983109798970344951906551423 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH4)) = q11EdgeS001G017082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 3 2 q11EdgeS001G017082P04LogH4 q11EdgeS001G017082P04LogH3 q11EdgeS001G017082P04LogH4_exact hBridge32
theorem q11EdgeS001G017082P04LogH2_exact : hsum (q11EdgeS001G017082P04LogY ^ 2) 2 4 = q11EdgeS001G017082P04LogH2 := by
  have hBridge1 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt2 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge6 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge8 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogH2 = N3.frac (40739045883546621564625043555796725959661535822918081948732699081448465952) (198573939604685280199386505380047634958141777472351790676357304678678942235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P04LogH3 = N3.frac (6802769022334797571204926403861212579329285485549) (46317845347016462854213983109798970344951906551423) := rfl
  have hInt19 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46317845347016462854213983109798970344951906551423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39714787920937056039877301076009526991628355494470358135271460935735788447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30112971916192652276449 : Int) * (6802769022334797571204926403861212579329285485549 : Int) * (39714787920937056039877301076009526991628355494470358135271460935735788447 : Int) = (204851592521913104949548495957439793606636065689544762692247629142535501 : Int) * 857440315355585966846689 * 46317845347016462854213983109798970344951906551423 := rfl
  have hBridge23 : ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH3) = N3.frac (204851592521913104949548495957439793606636065689544762692247629142535501) (39714787920937056039877301076009526991628355494470358135271460935735788447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39714787920937056039877301076009526991628355494470358135271460935735788447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198573939604685280199386505380047634958141777472351790676357304678678942235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39714787920937056039877301076009526991628355494470358135271460935735788447 + (204851592521913104949548495957439793606636065689544762692247629142535501 : Int) * 5) * (198573939604685280199386505380047634958141777472351790676357304678678942235 : Int) = (40739045883546621564625043555796725959661535822918081948732699081448465952 : Int) * 5 * 39714787920937056039877301076009526991628355494470358135271460935735788447 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH3)) = N3.frac (40739045883546621564625043555796725959661535822918081948732699081448465952) (198573939604685280199386505380047634958141777472351790676357304678678942235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198573939604685280199386505380047634958141777472351790676357304678678942235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (198573939604685280199386505380047634958141777472351790676357304678678942235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40739045883546621564625043555796725959661535822918081948732699081448465952 : Int) * 198573939604685280199386505380047634958141777472351790676357304678678942235 = (40739045883546621564625043555796725959661535822918081948732699081448465952 : Int) * 198573939604685280199386505380047634958141777472351790676357304678678942235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH3)) = q11EdgeS001G017082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 2 3 q11EdgeS001G017082P04LogH3 q11EdgeS001G017082P04LogH2 q11EdgeS001G017082P04LogH3_exact hBridge32
theorem q11EdgeS001G017082P04LogH1_exact : hsum (q11EdgeS001G017082P04LogY ^ 2) 1 5 = q11EdgeS001G017082P04LogH1 := by
  have hBridge1 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt2 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge6 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge8 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogH1 = N3.frac (57981874209931199436553150040013610771031807242869186190208344244266610358783791757120821311967753) (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P04LogH2 = N3.frac (40739045883546621564625043555796725959661535822918081948732699081448465952) (198573939604685280199386505380047634958141777472351790676357304678678942235) := rfl
  have hInt19 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198573939604685280199386505380047634958141777472351790676357304678678942235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30112971916192652276449 : Int) * (40739045883546621564625043555796725959661535822918081948732699081448465952 : Int) * (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 : Int) = (1226773744583723291582059434864231716638175993906989959912603050264004740402503342261931667964448 : Int) * 857440315355585966846689 * 198573939604685280199386505380047634958141777472351790676357304678678942235 := rfl
  have hBridge23 : ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH2) = N3.frac (1226773744583723291582059434864231716638175993906989959912603050264004740402503342261931667964448) (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 + (1226773744583723291582059434864231716638175993906989959912603050264004740402503342261931667964448 : Int) * 3) * (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 : Int) = (57981874209931199436553150040013610771031807242869186190208344244266610358783791757120821311967753 : Int) * 3 * 170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH2)) = N3.frac (57981874209931199436553150040013610771031807242869186190208344244266610358783791757120821311967753) (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57981874209931199436553150040013610771031807242869186190208344244266610358783791757120821311967753 : Int) * 170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 = (57981874209931199436553150040013610771031807242869186190208344244266610358783791757120821311967753 : Int) * 170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH2)) = q11EdgeS001G017082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 1 4 q11EdgeS001G017082P04LogH2 q11EdgeS001G017082P04LogH1 q11EdgeS001G017082P04LogH2_exact hBridge32
theorem q11EdgeS001G017082P04LogH0_exact : hsum (q11EdgeS001G017082P04LogY ^ 2) 0 6 = q11EdgeS001G017082P04LogH0 := by
  have hBridge1 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt2 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge6 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge8 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P04LogH0 = N3.frac (147738340272868384644936088888738129297109041107933341117453717714741998856084531423141673055255972812757846078650562270532) (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P04LogH1 = N3.frac (57981874209931199436553150040013610771031807242869186190208344244266610358783791757120821311967753) (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915) := rfl
  have hInt19 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30112971916192652276449 : Int) * (57981874209931199436553150040013610771031807242869186190208344244266610358783791757120821311967753 : Int) * (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 : Int) = (1746006549731873236984442839891385127903026395401228698777444219358320352782824014100272167311152508718311890423129349097 : Int) * 857440315355585966846689 * 170265301396042428434913271815448137163180893746886588690887223582007816855143865244576668932009915 := rfl
  have hBridge23 : ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH1) = N3.frac (1746006549731873236984442839891385127903026395401228698777444219358320352782824014100272167311152508718311890423129349097) (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 + (1746006549731873236984442839891385127903026395401228698777444219358320352782824014100272167311152508718311890423129349097 : Int) * 1) * (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 : Int) = (147738340272868384644936088888738129297109041107933341117453717714741998856084531423141673055255972812757846078650562270532 : Int) * 1 * 145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH1)) = N3.frac (147738340272868384644936088888738129297109041107933341117453717714741998856084531423141673055255972812757846078650562270532) (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147738340272868384644936088888738129297109041107933341117453717714741998856084531423141673055255972812757846078650562270532 : Int) * 145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 = (147738340272868384644936088888738129297109041107933341117453717714741998856084531423141673055255972812757846078650562270532 : Int) * 145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P04LogY ^ 2) * q11EdgeS001G017082P04LogH1)) = q11EdgeS001G017082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 0 5 q11EdgeS001G017082P04LogH1 q11EdgeS001G017082P04LogH0 q11EdgeS001G017082P04LogH1_exact hBridge32
theorem q11EdgeS001G017082P04LogP0_exact : (q11EdgeS001G017082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P04LogP0 := by
  have hBridge1 : q11EdgeS001G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P04LogP1_exact : (q11EdgeS001G017082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P04LogP1 := by
  have hBridge1 : q11EdgeS001G017082P04LogP1 = N3.frac (30112971916192652276449) (857440315355585966846689) := rfl
  have hBridge2 : q11EdgeS001G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt4 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge8 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge10 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30112971916192652276449 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 1 * 857440315355585966846689 := rfl
  have hBridge15 : (q11EdgeS001G017082P04LogP0 * (q11EdgeS001G017082P04LogY ^ 2)) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30112971916192652276449 : Int) * 857440315355585966846689 = (30112971916192652276449 : Int) * 857440315355585966846689 := rfl
  have hBridge19 : (q11EdgeS001G017082P04LogP0 * (q11EdgeS001G017082P04LogY ^ 2)) = q11EdgeS001G017082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 0 q11EdgeS001G017082P04LogP0 q11EdgeS001G017082P04LogP1 q11EdgeS001G017082P04LogP0_exact hBridge19
theorem q11EdgeS001G017082P04LogP2_exact : (q11EdgeS001G017082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P04LogP2 := by
  have hBridge1 : q11EdgeS001G017082P04LogP2 = N3.frac (906791077625407376236561525312188981920049601) (735203894397086711971650525552364608650030262721) := rfl
  have hBridge2 : q11EdgeS001G017082P04LogP1 = N3.frac (30112971916192652276449) (857440315355585966846689) := rfl
  have hBridge3 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt4 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge8 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge10 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge9.trans hBridge8
  have hInt11 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (735203894397086711971650525552364608650030262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30112971916192652276449 : Int) * (30112971916192652276449 : Int) * (735203894397086711971650525552364608650030262721 : Int) = (906791077625407376236561525312188981920049601 : Int) * 857440315355585966846689 * 857440315355585966846689 := rfl
  have hBridge15 : (q11EdgeS001G017082P04LogP1 * (q11EdgeS001G017082P04LogY ^ 2)) = N3.frac (906791077625407376236561525312188981920049601) (735203894397086711971650525552364608650030262721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (735203894397086711971650525552364608650030262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (735203894397086711971650525552364608650030262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (906791077625407376236561525312188981920049601 : Int) * 735203894397086711971650525552364608650030262721 = (906791077625407376236561525312188981920049601 : Int) * 735203894397086711971650525552364608650030262721 := rfl
  have hBridge19 : (q11EdgeS001G017082P04LogP1 * (q11EdgeS001G017082P04LogY ^ 2)) = q11EdgeS001G017082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 1 q11EdgeS001G017082P04LogP1 q11EdgeS001G017082P04LogP2 q11EdgeS001G017082P04LogP1_exact hBridge19
theorem q11EdgeS001G017082P04LogP3_exact : (q11EdgeS001G017082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P04LogP3 := by
  have hBridge1 : q11EdgeS001G017082P04LogP3 = N3.frac (27306174254387963654038999584445039749238726335014198774547644146849) (630393459062492953013925413904913126851243738007466002147166046598980769) := rfl
  have hBridge2 : q11EdgeS001G017082P04LogP2 = N3.frac (906791077625407376236561525312188981920049601) (735203894397086711971650525552364608650030262721) := rfl
  have hBridge3 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt4 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge8 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge10 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge9.trans hBridge8
  have hInt11 : (735203894397086711971650525552364608650030262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630393459062492953013925413904913126851243738007466002147166046598980769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (906791077625407376236561525312188981920049601 : Int) * (30112971916192652276449 : Int) * (630393459062492953013925413904913126851243738007466002147166046598980769 : Int) = (27306174254387963654038999584445039749238726335014198774547644146849 : Int) * 735203894397086711971650525552364608650030262721 * 857440315355585966846689 := rfl
  have hBridge15 : (q11EdgeS001G017082P04LogP2 * (q11EdgeS001G017082P04LogY ^ 2)) = N3.frac (27306174254387963654038999584445039749238726335014198774547644146849) (630393459062492953013925413904913126851243738007466002147166046598980769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630393459062492953013925413904913126851243738007466002147166046598980769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630393459062492953013925413904913126851243738007466002147166046598980769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27306174254387963654038999584445039749238726335014198774547644146849 : Int) * 630393459062492953013925413904913126851243738007466002147166046598980769 = (27306174254387963654038999584445039749238726335014198774547644146849 : Int) * 630393459062492953013925413904913126851243738007466002147166046598980769 := rfl
  have hBridge19 : (q11EdgeS001G017082P04LogP2 * (q11EdgeS001G017082P04LogY ^ 2)) = q11EdgeS001G017082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 2 q11EdgeS001G017082P04LogP2 q11EdgeS001G017082P04LogP3 q11EdgeS001G017082P04LogP2_exact hBridge19
theorem q11EdgeS001G017082P04LogP4_exact : (q11EdgeS001G017082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P04LogP4 := by
  have hBridge1 : q11EdgeS001G017082P04LogP4 = N3.frac (822270058461047585913726050880305237957699350423909307902384635808680106657784430300259201) (540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841) := rfl
  have hBridge2 : q11EdgeS001G017082P04LogP3 = N3.frac (27306174254387963654038999584445039749238726335014198774547644146849) (630393459062492953013925413904913126851243738007466002147166046598980769) := rfl
  have hBridge3 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt4 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge8 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge10 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge9.trans hBridge8
  have hInt11 : (630393459062492953013925413904913126851243738007466002147166046598980769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27306174254387963654038999584445039749238726335014198774547644146849 : Int) * (30112971916192652276449 : Int) * (540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841 : Int) = (822270058461047585913726050880305237957699350423909307902384635808680106657784430300259201 : Int) * 630393459062492953013925413904913126851243738007466002147166046598980769 * 857440315355585966846689 := rfl
  have hBridge15 : (q11EdgeS001G017082P04LogP3 * (q11EdgeS001G017082P04LogY ^ 2)) = N3.frac (822270058461047585913726050880305237957699350423909307902384635808680106657784430300259201) (540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (822270058461047585913726050880305237957699350423909307902384635808680106657784430300259201 : Int) * 540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841 = (822270058461047585913726050880305237957699350423909307902384635808680106657784430300259201 : Int) * 540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841 := rfl
  have hBridge19 : (q11EdgeS001G017082P04LogP3 * (q11EdgeS001G017082P04LogY ^ 2)) = q11EdgeS001G017082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 3 q11EdgeS001G017082P04LogP3 q11EdgeS001G017082P04LogP4 q11EdgeS001G017082P04LogP3_exact hBridge19
theorem q11EdgeS001G017082P04LogP5_exact : (q11EdgeS001G017082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P04LogP5 := by
  have hBridge1 : q11EdgeS001G017082P04LogP5 = N3.frac (24760995177963616333178002900095813937545743339799153107221400108861986465977891196995407058737652623667407857249) (463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449) := rfl
  have hBridge2 : q11EdgeS001G017082P04LogP4 = N3.frac (822270058461047585913726050880305237957699350423909307902384635808680106657784430300259201) (540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841) := rfl
  have hBridge3 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt4 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge8 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge10 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge9.trans hBridge8
  have hInt11 : (540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (822270058461047585913726050880305237957699350423909307902384635808680106657784430300259201 : Int) * (30112971916192652276449 : Int) * (463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449 : Int) = (24760995177963616333178002900095813937545743339799153107221400108861986465977891196995407058737652623667407857249 : Int) * 540524766336642629952105624810946467184701249990116154574245154228596243984583699189132282323841 * 857440315355585966846689 := rfl
  have hBridge15 : (q11EdgeS001G017082P04LogP4 * (q11EdgeS001G017082P04LogY ^ 2)) = N3.frac (24760995177963616333178002900095813937545743339799153107221400108861986465977891196995407058737652623667407857249) (463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24760995177963616333178002900095813937545743339799153107221400108861986465977891196995407058737652623667407857249 : Int) * 463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449 = (24760995177963616333178002900095813937545743339799153107221400108861986465977891196995407058737652623667407857249 : Int) * 463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449 := rfl
  have hBridge19 : (q11EdgeS001G017082P04LogP4 * (q11EdgeS001G017082P04LogY ^ 2)) = q11EdgeS001G017082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 4 q11EdgeS001G017082P04LogP4 q11EdgeS001G017082P04LogP5 q11EdgeS001G017082P04LogP4_exact hBridge19
theorem q11EdgeS001G017082P04LogP6_exact : (q11EdgeS001G017082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P04LogP6 := by
  have hBridge1 : q11EdgeS001G017082P04LogP6 = N3.frac (745627152411000062798965502926234979115911329631999672364824345260908835681985645203457185568760698547123581964076977637829969076628801) (397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361) := rfl
  have hBridge2 : q11EdgeS001G017082P04LogP5 = N3.frac (24760995177963616333178002900095813937545743339799153107221400108861986465977891196995407058737652623667407857249) (463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449) := rfl
  have hBridge3 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hInt4 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge8 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge10 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge9.trans hBridge8
  have hInt11 : (463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24760995177963616333178002900095813937545743339799153107221400108861986465977891196995407058737652623667407857249 : Int) * (30112971916192652276449 : Int) * (397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361 : Int) = (745627152411000062798965502926234979115911329631999672364824345260908835681985645203457185568760698547123581964076977637829969076628801 : Int) * 463467726105195274310957606504275378314939729246133690218019915858360884137465737806480637739507366044569949803896612449 * 857440315355585966846689 := rfl
  have hBridge15 : (q11EdgeS001G017082P04LogP5 * (q11EdgeS001G017082P04LogY ^ 2)) = N3.frac (745627152411000062798965502926234979115911329631999672364824345260908835681985645203457185568760698547123581964076977637829969076628801) (397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (745627152411000062798965502926234979115911329631999672364824345260908835681985645203457185568760698547123581964076977637829969076628801 : Int) * 397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361 = (745627152411000062798965502926234979115911329631999672364824345260908835681985645203457185568760698547123581964076977637829969076628801 : Int) * 397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361 := rfl
  have hBridge19 : (q11EdgeS001G017082P04LogP5 * (q11EdgeS001G017082P04LogY ^ 2)) = q11EdgeS001G017082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04LogY ^ 2) 5 q11EdgeS001G017082P04LogP5 q11EdgeS001G017082P04LogP6 q11EdgeS001G017082P04LogP5_exact hBridge19
def q11EdgeS001G017082P04LogPositive : QI := ⟨((1107216241757 : Rat) / 1099511627776), ((1107216243363 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P04LogPositive_exact : logPos q11EdgeS001G017082P04LogArgument q11EdgeS001G017082P04LogK = q11EdgeS001G017082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P04LogArgument q11EdgeS001G017082P04LogK q11EdgeS001G017082P04LogDown q11EdgeS001G017082P04LogUp q11EdgeS001G017082P04LogY q11EdgeS001G017082P04LogH0 q11EdgeS001G017082P04LogP6 q11EdgeS001G017082P04LogPositive
    q11EdgeS001G017082P04LogDown_exact q11EdgeS001G017082P04LogUp_exact q11EdgeS001G017082P04LogY_exact q11EdgeS001G017082P04LogH0_exact q11EdgeS001G017082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P04LogDown = N3.frac (376224917745) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G017082P04LogUp = N3.frac (752449835491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082P04LogY = N3.frac (-173530896143) (925980731633) := rfl
  have hBridge7 : q11EdgeS001G017082P04LogH0 = N3.frac (147738340272868384644936088888738129297109041107933341117453717714741998856084531423141673055255972812757846078650562270532) (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435) := rfl
  have hBridge8 : q11EdgeS001G017082P04LogP6 = N3.frac (745627152411000062798965502926234979115911329631999672364824345260908835681985645203457185568760698547123581964076977637829969076628801) (397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376224917745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376224917744 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (925980731633 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925980731632 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173530896143 : Int) * 1 < (0 : Int) * 925980731633 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173530896142 rfl
  have hBridge16 : q11EdgeS001G017082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082P04LogY) = N3.frac (173530896143) (925980731633) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173530896143) (925980731633))
  have hInt18 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173530896143 : Int) * (147738340272868384644936088888738129297109041107933341117453717714741998856084531423141673055255972812757846078650562270532 : Int) * (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 : Int) = (-25637166582230317936528580371824232597380734602647098270819852653366133103535429626018017653726885718451113373282690530956242761358076 : Int) * 925980731633 * 145992333723136511407951646048846744169206014712532112418676273495383678503301707409041400887944820304039534188227432921435 := rfl
  have hBridge22 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0) = N3.frac (-25637166582230317936528580371824232597380734602647098270819852653366133103535429626018017653726885718451113373282690530956242761358076) (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25637166582230317936528580371824232597380734602647098270819852653366133103535429626018017653726885718451113373282690530956242761358076 : Int) * (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 : Int) = (-51274333164460635873057160743648465194761469205294196541639705306732266207070859252036035307453771436902226746565381061912485522716152 : Int) * 1 * 135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) = N3.frac (-51274333164460635873057160743648465194761469205294196541639705306732266207070859252036035307453771436902226746565381061912485522716152) (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367980958479545238021104733591974711742396231386804318958992583896389817181207929782124569336428270627782798069774816138630737125322093482676421724454142513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173530896143 : Int) * (745627152411000062798965502926234979115911329631999672364824345260908835681985645203457185568760698547123581964076977637829969076628801 : Int) * (367980958479545238021104733591974711742396231386804318958992583896389817181207929782124569336428270627782798069774816138630737125322093482676421724454142513 : Int) = (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543 : Int) * 925980731633 * 397395913228774978631051202855450455734047119072451295518514319746865502303246164227330716864050950594606429605487056510204455166316709631831361 := rfl
  have hBridge32 : ((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) = N3.frac (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543) (367980958479545238021104733591974711742396231386804318958992583896389817181207929782124569336428270627782798069774816138630737125322093482676421724454142513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (925980731633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173530896143 : Int) * (-173530896143 : Int) * (857440315355585966846689 : Int) = (30112971916192652276449 : Int) * 925980731633 * 925980731633 := rfl
  have hBridge37 : (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) = N3.frac (30112971916192652276449) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082P04LogY ^ 2) = (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogY) := pow_two q11EdgeS001G017082P04LogY
  have hBridge39 : (q11EdgeS001G017082P04LogY ^ 2) = N3.frac (30112971916192652276449) (857440315355585966846689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 857440315355585966846689 - (30112971916192652276449 : Int) * 1) * (857440315355585966846689 : Int) = (827327343439393314570240 : Int) * 1 * 857440315355585966846689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2)) = N3.frac (827327343439393314570240) (857440315355585966846689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (367980958479545238021104733591974711742396231386804318958992583896389817181207929782124569336428270627782798069774816138630737125322093482676421724454142513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (857440315355585966846689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (355057609682034079818493242502257891203971877413707100752341329993337181850743147996855353974368298007454949436389476432177298147578997760223750563907502080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (827327343439393314570240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543 : Int) * 857440315355585966846689 * (355057609682034079818493242502257891203971877413707100752341329993337181850743147996855353974368298007454949436389476432177298147578997760223750563907502080 : Int) = (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543 : Int) * 367980958479545238021104733591974711742396231386804318958992583896389817181207929782124569336428270627782798069774816138630737125322093482676421724454142513 * (827327343439393314570240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))) = N3.frac (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543) (355057609682034079818493242502257891203971877413707100752341329993337181850743147996855353974368298007454949436389476432177298147578997760223750563907502080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (355057609682034079818493242502257891203971877413707100752341329993337181850743147996855353974368298007454949436389476432177298147578997760223750563907502080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543 : Int) * (177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040 : Int) = (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543 : Int) * 1 * 355057609682034079818493242502257891203971877413707100752341329993337181850743147996855353974368298007454949436389476432177298147578997760223750563907502080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2)))) = N3.frac (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543) (177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G017082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G017082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G017082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((752449835491 : Int) * 549755813888 - (376224917745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G017082P04LogUp - q11EdgeS001G017082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752449835490 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376224917745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (752449835490 : Int) = (1 : Int) * 1099511627776 * (376224917745 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082P04LogUp - q11EdgeS001G017082P04LogDown) / q11EdgeS001G017082P04LogDown) = N3.frac (1) (752449835490) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-51274333164460635873057160743648465194761469205294196541639705306732266207070859252036035307453771436902226746565381061912485522716152 : Int) * 177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040 - (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543 : Int) * 135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355) * (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) = (-1414021930836496277090382684504292005646927231496862219071136038570463492544674463828956541472500087751932238200852399759298916845304031329396324008812122619 : Int) * 135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 * 177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) = N3.frac (-1414021930836496277090382684504292005646927231496862219071136038570463492544674463828956541472500087751932238200852399759298916845304031329396324008812122619) (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1414021930836496277090382684504292005646927231496862219071136038570463492544674463828956541472500087751932238200852399759298916845304031329396324008812122619 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840) * (355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 : Int) = (358031165313727229042146455782235599994097664560526563885119209247766902097774268771417015891434320889116304985851593547433418845070149635416994261530462919079449327451381 : Int) * 3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) + ((q11EdgeS001G017082P04LogK : Rat) * L2.lo)) = N3.frac (358031165313727229042146455782235599994097664560526563885119209247766902097774268771417015891434320889116304985851593547433418845070149635416994261530462919079449327451381) (355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-51274333164460635873057160743648465194761469205294196541639705306732266207070859252036035307453771436902226746565381061912485522716152 : Int) * 177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040 + (129389347946434083948333760576132244750976982901167573554550360663908745402521703573817974973479691164801033293194389963327605831729374074893614543 : Int) * 135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355) * (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) = (-1414021925402143663340151158674274061449372951955828937222097949279348344660507156923044991372145138865785209279209001445134538385544586396762612863280311813 : Int) * 135186087993759045693070316142197761821691362252214647631452860944633384868534169432762253193406400554867241372971355071991811908253355 * 177528804841017039909246621251128945601985938706853550376170664996668590925371573998427676987184149003727474718194738216088649073789498880111875281953751040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) = N3.frac (-1414021925402143663340151158674274061449372951955828937222097949279348344660507156923044991372145138865785209279209001445134538385544586396762612863280311813) (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752449835490 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1414021925402143663340151158674274061449372951955828937222097949279348344660507156923044991372145138865785209279209001445134538385544586396762612863280311813 : Int) * 752449835490 + (1 : Int) * 3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840) * (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) = (-1414021925397189040818061572725636991269881792296406543329584235656741378058072289256099834958942051946028818425063029773082057460710380037503037292444872197 : Int) * 3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 * 752449835490 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) + ((q11EdgeS001G017082P04LogUp - q11EdgeS001G017082P04LogDown) / q11EdgeS001G017082P04LogDown)) = N3.frac (-1414021925397189040818061572725636991269881792296406543329584235656741378058072289256099834958942051946028818425063029773082057460710380037503037292444872197) (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1414021925397189040818061572725636991269881792296406543329584235656741378058072289256099834958942051946028818425063029773082057460710380037503037292444872197 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840) * (355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 : Int) = (358031165832459990070415014435302018646940548366087924383245736303450988287273298169640586460703848506936795079965048770933996134914455655864630863690574286778566869893899 : Int) * 3728104901661357838094179046273707857641704712843924557899583964930040409432803053966981216730867129078276969082089502537861630549579476482349380921028771840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) + ((q11EdgeS001G017082P04LogUp - q11EdgeS001G017082P04LogDown) / q11EdgeS001G017082P04LogDown)) + ((q11EdgeS001G017082P04LogK : Rat) * L2.hi)) = N3.frac (358031165832459990070415014435302018646940548366087924383245736303450988287273298169640586460703848506936795079965048770933996134914455655864630863690574286778566869893899) (355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107216241757 : Int) * 355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 ≤ (358031165313727229042146455782235599994097664560526563885119209247766902097774268771417015891434320889116304985851593547433418845070149635416994261530462919079449327451381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296868931387224501101662386096985246460978529739499914371019156715651846539888602594213529569288055195404476541622263070642518888092705119770546365165897495776364809158656 rfl
  have hInt115 : (358031165313727229042146455782235599994097664560526563885119209247766902097774268771417015891434320889116304985851593547433418845070149635416994261530462919079449327451381 : Int) * 1099511627776 < ((1107216241757 : Int)+1) * 355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58670857971044030515900770629251846285918663486734956339314091892941179567213129084461284343186303275347950471974224216674912614209414753500383059218102504223635190841343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) + ((q11EdgeS001G017082P04LogK : Rat) * L2.lo))) = N3.frac (1107216241757) 1099511627776 := root129_rdn_cert (1107216241757 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107216243363 : Int)-1) * 355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 < (358031165832459990070415014435302018646940548366087924383245736303450988287273298169640586460703848506936795079965048770933996134914455655864630863690574286778566869893899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8209470296609730427183867316419610721784364376776385687069339359003956254485057709482474392337398382527708134069791758576423840647969133110587905144294385506097901338623 rfl
  have hInt119 : (358031165832459990070415014435302018646940548366087924383245736303450988287273298169640586460703848506936795079965048770933996134914455655864630863690574286778566869893899 : Int) * 1099511627776 ≤ (1107216243363 : Int) * 355539789358268531617563156726237092746897193226234870710333248608593026107101731678674813912474358470752427013596487287317431502302119873270929424384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347330319061658801190379289409817482025112828849458485023263909249589069852616673969192339520136960088224718879526695528741007661654150740160341519239705614493902098661376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) + ((q11EdgeS001G017082P04LogUp - q11EdgeS001G017082P04LogDown) / q11EdgeS001G017082P04LogDown)) + ((q11EdgeS001G017082P04LogK : Rat) * L2.hi))) = N3.frac (1107216243363) 1099511627776 := root129_rup_cert (1107216243363 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082P04LogPositive.lo = N3.frac (1107216241757) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G017082P04LogPositive.hi = N3.frac (1107216243363) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107216241757 : Int) * 1099511627776 = (1107216241757 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) + ((q11EdgeS001G017082P04LogK : Rat) * L2.lo))) = q11EdgeS001G017082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107216243363 : Int) * 1099511627776 = (1107216243363 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082P04LogY * q11EdgeS001G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P04LogY) * q11EdgeS001G017082P04LogP6) / ((1 : Rat) - (q11EdgeS001G017082P04LogY ^ 2))))) + ((q11EdgeS001G017082P04LogUp - q11EdgeS001G017082P04LogDown) / q11EdgeS001G017082P04LogDown)) + ((q11EdgeS001G017082P04LogK : Rat) * L2.hi))) = q11EdgeS001G017082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082P04LogValue : QI := ⟨((1107216241757 : Rat) / 1099511627776), ((1107216243363 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P04LogValue_exact : logI q11EdgeS001G017082P04LogArgument = q11EdgeS001G017082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P04LogArgument q11EdgeS001G017082P04LogK q11EdgeS001G017082P04LogPositive q11EdgeS001G017082P04LogValue q11EdgeS001G017082P04LogK_exact q11EdgeS001G017082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P04LogArgument = N3.frac (4293858019439067986301163215265860879438521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (4293858019439067986301163215265860879438521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4293858019439067986301163215265860879438520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P04LogPositive.lo = N3.frac (1107216241757) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082P04LogPositive.hi = N3.frac (1107216243363) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082P04LogValue.lo = N3.frac (1107216241757) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082P04LogValue.hi = N3.frac (1107216243363) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1107216241757 : Int) * 1099511627776 = (1107216241757 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082P04LogPositive.lo = q11EdgeS001G017082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107216243363 : Int) * 1099511627776 = (1107216243363 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082P04LogPositive.hi = q11EdgeS001G017082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P04AtanMagnitude : Rat := ((2068308568308134066539 : Rat) / 126323733725000000000)
def q11EdgeS001G017082P04AtanReduced : Rat := ((126323733725000000000 : Rat) / 2068308568308134066539)
def q11EdgeS001G017082P04AtanRatio : Rat := ((126323733725000000000 : Rat) / 2068308568308134066539)
def q11EdgeS001G017082P04AtanDown : Rat := ((67153623121 : Rat) / 1099511627776)
def q11EdgeS001G017082P04AtanUp : Rat := ((33576811561 : Rat) / 549755813888)
def q11EdgeS001G017082P04AtanIndex : Nat := 0
theorem q11EdgeS001G017082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P04AtanArgument = q11EdgeS001G017082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P04AtanArgument = N3.frac (2068308568308134066539) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (2068308568308134066539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068308568308134066539 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P04AtanMagnitude = N3.frac (2068308568308134066539) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2068308568308134066539 : Int) * 126323733725000000000 = (2068308568308134066539 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082P04AtanArgument = q11EdgeS001G017082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P04AtanMagnitude = q11EdgeS001G017082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P04AtanMagnitude = N3.frac (2068308568308134066539) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (2068308568308134066539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1941984834583134066538 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (2068308568308134066539 : Int) = (126323733725000000000 : Int) * 1 * (2068308568308134066539 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P04AtanMagnitude) = N3.frac (126323733725000000000) (2068308568308134066539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P04AtanReduced = N3.frac (126323733725000000000) (2068308568308134066539) := rfl
  have hInt14 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 2068308568308134066539 = (126323733725000000000 : Int) * 2068308568308134066539 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P04AtanMagnitude) = q11EdgeS001G017082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P04AtanIndex_exact : atIdx q11EdgeS001G017082P04AtanReduced = q11EdgeS001G017082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P04AtanReduced = N3.frac (126323733725000000000) (2068308568308134066539) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2068308568308134066539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2068308568308134066538 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 2068308568308134066539 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057718698508134066538 rfl
  have hBridge13 : q11EdgeS001G017082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P04AtanIndex]
theorem q11EdgeS001G017082P04AtanRatio_exact : (q11EdgeS001G017082P04AtanReduced - (q11EdgeS001G017082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P04AtanReduced * ((q11EdgeS001G017082P04AtanIndex : Rat) / 4)) = q11EdgeS001G017082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P04AtanReduced = N3.frac (126323733725000000000) (2068308568308134066539) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 2068308568308134066539) * (2068308568308134066539 : Int) = (126323733725000000000 : Int) * 2068308568308134066539 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P04AtanReduced - ((q11EdgeS001G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (2068308568308134066539) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2068308568308134066539 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P04AtanReduced * ((q11EdgeS001G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P04AtanReduced * ((q11EdgeS001G017082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (2068308568308134066539 : Int) = (126323733725000000000 : Int) * 2068308568308134066539 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P04AtanReduced - ((q11EdgeS001G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P04AtanReduced * ((q11EdgeS001G017082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (2068308568308134066539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P04AtanRatio = N3.frac (126323733725000000000) (2068308568308134066539) := rfl
  have hInt35 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2068308568308134066539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 2068308568308134066539 = (126323733725000000000 : Int) * 2068308568308134066539 := rfl
  have hBridge38 : ((q11EdgeS001G017082P04AtanReduced - ((q11EdgeS001G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P04AtanReduced * ((q11EdgeS001G017082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P04AtanDown_exact : rdn q11EdgeS001G017082P04AtanRatio = q11EdgeS001G017082P04AtanDown := by
  have hBridge1 : q11EdgeS001G017082P04AtanRatio = N3.frac (126323733725000000000) (2068308568308134066539) := rfl
  have hInt2 : 0 < (2068308568308134066539 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67153623121 : Int) * 2068308568308134066539 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617218242498857151781 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((67153623121 : Int)+1) * 2068308568308134066539 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1451090325809276914757 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P04AtanRatio) = N3.frac (67153623121) 1099511627776 := root129_rdn_cert (67153623121 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67153623121 : Int) * 1099511627776 = (67153623121 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P04AtanRatio) = q11EdgeS001G017082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P04AtanUp_exact : rup q11EdgeS001G017082P04AtanRatio = q11EdgeS001G017082P04AtanUp := by
  have hBridge1 : q11EdgeS001G017082P04AtanRatio = N3.frac (126323733725000000000) (2068308568308134066539) := rfl
  have hInt2 : 0 < (2068308568308134066539 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67153623122 : Int)-1) * 2068308568308134066539 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617218242498857151780 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (67153623122 : Int) * 2068308568308134066539 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1451090325809276914758 rfl
  have hBridge5 : (rup q11EdgeS001G017082P04AtanRatio) = N3.frac (67153623122) 1099511627776 := root129_rup_cert (67153623122 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P04AtanUp = N3.frac (33576811561) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67153623122 : Int) * 549755813888 = (33576811561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P04AtanRatio) = q11EdgeS001G017082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P04AtanH0 : Rat := ((8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G017082P04AtanH1 : Rat := ((2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G017082P04AtanH2 : Rat := ((1221172005850464892952575713832560436076700153464433847945699604191440704293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G017082P04AtanH3 : Rat := ((144270156018538913612057609554918318976068911831295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G017082P04AtanH4 : Rat := ((13257597533876425169742167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G017082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P04AtanP1 : Rat := ((4509609098277305780641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G017082P04AtanP2 : Rat := ((20336574219265454946690190239612914410370881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G017082P04AtanP3 : Rat := ((91710000126991192094140228977505137066876488584108353382039914721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G017082P04AtanP4 : Rat := ((413576250975692348411401950742957147216852798624106058319791360946501402718727972716161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G017082P04AtanP5 : Rat := ((1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G017082P04AtanP6 : Rat := ((8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G017082P04AtanH6_exact : hsum (-q11EdgeS001G017082P04AtanDown ^ 2) 6 0 = q11EdgeS001G017082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge8 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (-4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P04AtanH5_exact : hsum (-q11EdgeS001G017082P04AtanDown ^ 2) 5 1 = q11EdgeS001G017082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge8 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (-4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4509609098277305780641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH6)) = q11EdgeS001G017082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P04AtanDown ^ 2) 5 0 q11EdgeS001G017082P04AtanH6 q11EdgeS001G017082P04AtanH5 q11EdgeS001G017082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_429617c62de7630a : q11EdgeS001G017082P04AtanH4 = N3.frac (13257597533876425169742167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanH4_exact : hsum (-q11EdgeS001G017082P04AtanDown ^ 2) 4 2 = q11EdgeS001G017082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge8 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (-4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P04AtanH4 = N3.frac (13257597533876425169742167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_429617c62de7630a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4509609098277305780641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4509609098277305780641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH5) = N3.frac (-4509609098277305780641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4509609098277305780641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257597533876425169742167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH5)) = N3.frac (13257597533876425169742167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257597533876425169742167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257597533876425169742167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH5)) = q11EdgeS001G017082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P04AtanDown ^ 2) 4 1 q11EdgeS001G017082P04AtanH5 q11EdgeS001G017082P04AtanH4 q11EdgeS001G017082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_760c80b15a14ffd5 : q11EdgeS001G017082P04AtanH3 = N3.frac (144270156018538913612057609554918318976068911831295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanH3_exact : hsum (-q11EdgeS001G017082P04AtanDown ^ 2) 3 3 = q11EdgeS001G017082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge8 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (-4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P04AtanH3 = N3.frac (144270156018538913612057609554918318976068911831295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_760c80b15a14ffd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P04AtanH4 = N3.frac (13257597533876425169742167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_429617c62de7630a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4509609098277305780641 : Int) * (13257597533876425169742167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-59786582460067898586741269141957138552629989047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH4) = N3.frac (-59786582460067898586741269141957138552629989047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-59786582460067898586741269141957138552629989047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144270156018538913612057609554918318976068911831295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH4)) = N3.frac (144270156018538913612057609554918318976068911831295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144270156018538913612057609554918318976068911831295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144270156018538913612057609554918318976068911831295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH4)) = q11EdgeS001G017082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P04AtanDown ^ 2) 3 2 q11EdgeS001G017082P04AtanH4 q11EdgeS001G017082P04AtanH3 q11EdgeS001G017082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_435d33a6ba5ad549 : q11EdgeS001G017082P04AtanH2 = N3.frac (1221172005850464892952575713832560436076700153464433847945699604191440704293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanH2_exact : hsum (-q11EdgeS001G017082P04AtanDown ^ 2) 2 4 = q11EdgeS001G017082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge8 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (-4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P04AtanH2 = N3.frac (1221172005850464892952575713832560436076700153464433847945699604191440704293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_435d33a6ba5ad549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P04AtanH3 = N3.frac (144270156018538913612057609554918318976068911831295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_760c80b15a14ffd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4509609098277305780641 : Int) * (144270156018538913612057609554918318976068911831295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-650602008191089489729890836456419078349237414074018006514698660868960095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH3) = N3.frac (-650602008191089489729890836456419078349237414074018006514698660868960095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-650602008191089489729890836456419078349237414074018006514698660868960095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221172005850464892952575713832560436076700153464433847945699604191440704293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH3)) = N3.frac (1221172005850464892952575713832560436076700153464433847945699604191440704293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221172005850464892952575713832560436076700153464433847945699604191440704293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221172005850464892952575713832560436076700153464433847945699604191440704293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH3)) = q11EdgeS001G017082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P04AtanDown ^ 2) 2 3 q11EdgeS001G017082P04AtanH3 q11EdgeS001G017082P04AtanH2 q11EdgeS001G017082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_49650c1bc7e7a3e9 : q11EdgeS001G017082P04AtanH1 = N3.frac (2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanH1_exact : hsum (-q11EdgeS001G017082P04AtanDown ^ 2) 1 5 = q11EdgeS001G017082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge8 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (-4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P04AtanH1 = N3.frac (2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49650c1bc7e7a3e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P04AtanH2 = N3.frac (1221172005850464892952575713832560436076700153464433847945699604191440704293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_435d33a6ba5ad549
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4509609098277305780641 : Int) * (1221172005850464892952575713832560436076700153464433847945699604191440704293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5507008388144803765167830507886137498882330431571267815522814873870405656726432637828433204991813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH2) = N3.frac (-5507008388144803765167830507886137498882330431571267815522814873870405656726432637828433204991813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5507008388144803765167830507886137498882330431571267815522814873870405656726432637828433204991813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH2)) = N3.frac (2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH2)) = q11EdgeS001G017082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P04AtanDown ^ 2) 1 4 q11EdgeS001G017082P04AtanH2 q11EdgeS001G017082P04AtanH1 q11EdgeS001G017082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86d44b195a49585c : q11EdgeS001G017082P04AtanH0 = N3.frac (8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanH0_exact : hsum (-q11EdgeS001G017082P04AtanDown ^ 2) 0 6 = q11EdgeS001G017082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge8 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (-4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P04AtanH0 = N3.frac (8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86d44b195a49585c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P04AtanH1 = N3.frac (2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49650c1bc7e7a3e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4509609098277305780641 : Int) * (2461558018100506341401082240117946554867241392890362681473310242160793377619913402638692777206753467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11100664434363496343391488256081710345185216144851948977465366122936467319321690624736379339624003711681329827623668232347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH1) = N3.frac (-11100664434363496343391488256081710345185216144851948977465366122936467319321690624736379339624003711681329827623668232347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11100664434363496343391488256081710345185216144851948977465366122936467319321690624736379339624003711681329827623668232347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH1)) = N3.frac (8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P04AtanDown ^ 2)) * q11EdgeS001G017082P04AtanH1)) = q11EdgeS001G017082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P04AtanDown ^ 2) 0 5 q11EdgeS001G017082P04AtanH1 q11EdgeS001G017082P04AtanH0 q11EdgeS001G017082P04AtanH1_exact hBridge33
theorem q11EdgeS001G017082P04AtanP0_exact : (q11EdgeS001G017082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a6aff44af32e5fd1 : q11EdgeS001G017082P04AtanP1 = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanP1_exact : (q11EdgeS001G017082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P04AtanP1 = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6aff44af32e5fd1
  have hBridge2 : q11EdgeS001G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge10 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4509609098277305780641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P04AtanP0 * (q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4509609098277305780641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4509609098277305780641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P04AtanP0 * (q11EdgeS001G017082P04AtanDown ^ 2)) = q11EdgeS001G017082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04AtanDown ^ 2) 0 q11EdgeS001G017082P04AtanP0 q11EdgeS001G017082P04AtanP1 q11EdgeS001G017082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_85c400568bb8aa00 : q11EdgeS001G017082P04AtanP2 = N3.frac (20336574219265454946690190239612914410370881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanP2_exact : (q11EdgeS001G017082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P04AtanP2 = N3.frac (20336574219265454946690190239612914410370881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85c400568bb8aa00
  have hBridge2 : q11EdgeS001G017082P04AtanP1 = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6aff44af32e5fd1
  have hBridge3 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge10 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4509609098277305780641 : Int) * (4509609098277305780641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20336574219265454946690190239612914410370881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P04AtanP1 * (q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (20336574219265454946690190239612914410370881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20336574219265454946690190239612914410370881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20336574219265454946690190239612914410370881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P04AtanP1 * (q11EdgeS001G017082P04AtanDown ^ 2)) = q11EdgeS001G017082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04AtanDown ^ 2) 1 q11EdgeS001G017082P04AtanP1 q11EdgeS001G017082P04AtanP2 q11EdgeS001G017082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c47321d2c47ce1a2 : q11EdgeS001G017082P04AtanP3 = N3.frac (91710000126991192094140228977505137066876488584108353382039914721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanP3_exact : (q11EdgeS001G017082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P04AtanP3 = N3.frac (91710000126991192094140228977505137066876488584108353382039914721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c47321d2c47ce1a2
  have hBridge2 : q11EdgeS001G017082P04AtanP2 = N3.frac (20336574219265454946690190239612914410370881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85c400568bb8aa00
  have hBridge3 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge10 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20336574219265454946690190239612914410370881 : Int) * (4509609098277305780641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (91710000126991192094140228977505137066876488584108353382039914721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P04AtanP2 * (q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (91710000126991192094140228977505137066876488584108353382039914721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91710000126991192094140228977505137066876488584108353382039914721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (91710000126991192094140228977505137066876488584108353382039914721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P04AtanP2 * (q11EdgeS001G017082P04AtanDown ^ 2)) = q11EdgeS001G017082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04AtanDown ^ 2) 2 q11EdgeS001G017082P04AtanP2 q11EdgeS001G017082P04AtanP3 q11EdgeS001G017082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ee59e5000f3eb1de : q11EdgeS001G017082P04AtanP4 = N3.frac (413576250975692348411401950742957147216852798624106058319791360946501402718727972716161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanP4_exact : (q11EdgeS001G017082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P04AtanP4 = N3.frac (413576250975692348411401950742957147216852798624106058319791360946501402718727972716161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee59e5000f3eb1de
  have hBridge2 : q11EdgeS001G017082P04AtanP3 = N3.frac (91710000126991192094140228977505137066876488584108353382039914721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c47321d2c47ce1a2
  have hBridge3 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge10 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91710000126991192094140228977505137066876488584108353382039914721 : Int) * (4509609098277305780641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (413576250975692348411401950742957147216852798624106058319791360946501402718727972716161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P04AtanP3 * (q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (413576250975692348411401950742957147216852798624106058319791360946501402718727972716161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (413576250975692348411401950742957147216852798624106058319791360946501402718727972716161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (413576250975692348411401950742957147216852798624106058319791360946501402718727972716161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P04AtanP3 * (q11EdgeS001G017082P04AtanDown ^ 2)) = q11EdgeS001G017082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04AtanDown ^ 2) 3 q11EdgeS001G017082P04AtanP3 q11EdgeS001G017082P04AtanP4 q11EdgeS001G017082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb2f9adabcba9ee3 : q11EdgeS001G017082P04AtanP5 = N3.frac (1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanP5_exact : (q11EdgeS001G017082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P04AtanP5 = N3.frac (1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb2f9adabcba9ee3
  have hBridge2 : q11EdgeS001G017082P04AtanP4 = N3.frac (413576250975692348411401950742957147216852798624106058319791360946501402718727972716161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee59e5000f3eb1de
  have hBridge3 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge10 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (413576250975692348411401950742957147216852798624106058319791360946501402718727972716161 : Int) * (4509609098277305780641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P04AtanP4 * (q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P04AtanP4 * (q11EdgeS001G017082P04AtanDown ^ 2)) = q11EdgeS001G017082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04AtanDown ^ 2) 4 q11EdgeS001G017082P04AtanP4 q11EdgeS001G017082P04AtanP5 q11EdgeS001G017082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f32ed3388e7387ee : q11EdgeS001G017082P04AtanP6 = N3.frac (8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanP6_exact : (q11EdgeS001G017082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P04AtanP6 = N3.frac (8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f32ed3388e7387ee
  have hBridge2 : q11EdgeS001G017082P04AtanP5 = N3.frac (1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb2f9adabcba9ee3
  have hBridge3 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67153623121 : Int) * (67153623121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4509609098277305780641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P04AtanDown ^ 2) = (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanDown) := pow_two q11EdgeS001G017082P04AtanDown
  have hBridge10 : (q11EdgeS001G017082P04AtanDown ^ 2) = N3.frac (4509609098277305780641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1865067224231400676376436588597061784689250721243810288549493016009291833137654972866613797457356375221639201 : Int) * (4509609098277305780641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P04AtanP5 * (q11EdgeS001G017082P04AtanDown ^ 2)) = N3.frac (8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P04AtanP5 * (q11EdgeS001G017082P04AtanDown ^ 2)) = q11EdgeS001G017082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P04AtanDown ^ 2) 5 q11EdgeS001G017082P04AtanP5 q11EdgeS001G017082P04AtanP6 q11EdgeS001G017082P04AtanP5_exact hBridge19
def q11EdgeS001G017082P04AtanSeries : QI := ⟨((725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Rat) / (3465 * 2 ^ 520)), ((725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G017082P04AtanShifted : QI := ⟨((725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Rat) / (3465 * 2 ^ 520)), ((725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G017082P04AtanPositive : QI := ⟨((342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639 : Rat) / (66089630126953125 * 2 ^ 520)), ((342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G017082P04AtanValue : QI := ⟨((415009629213 : Rat) / 274877906944), ((830019258427 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8df6be1642304927 : q11EdgeS001G017082P04AtanSeries.lo = N3.frac (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70f710d028b7741b : q11EdgeS001G017082P04AtanSeries.hi = N3.frac (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanSeries_exact : atser q11EdgeS001G017082P04AtanRatio = q11EdgeS001G017082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P04AtanRatio q11EdgeS001G017082P04AtanDown q11EdgeS001G017082P04AtanUp q11EdgeS001G017082P04AtanH0 q11EdgeS001G017082P04AtanP6 q11EdgeS001G017082P04AtanSeries
    q11EdgeS001G017082P04AtanDown_exact q11EdgeS001G017082P04AtanUp_exact q11EdgeS001G017082P04AtanH0_exact q11EdgeS001G017082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P04AtanDown = N3.frac (67153623121) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P04AtanUp = N3.frac (33576811561) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082P04AtanH0 = N3.frac (8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86d44b195a49585c
  have hBridge7 : q11EdgeS001G017082P04AtanP6 = N3.frac (8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f32ed3388e7387ee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67153623121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67153623121 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67153623121 : Int) * (8936395163136774766814368442734354434207245356008407522980769304290407542969033048766984769776053582213723161057946396315493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (600111312845614284866114756171018508393988545044966071705631728390963396476038058730691708977088053830682354031914115940390719935313653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanH0) = N3.frac (600111312845614284866114756171018508393988545044966071705631728390963396476038058730691708977088053830682354031914115940390719935313653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67153623121 : Int) * (8410724123292724470033963668544816035681505332526310086284686022838486727623900934322048046128915589397979577842025466028952507841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (564810597950302756621955254267265138558433097490423610351142796291512136360816023175302588130595620470853503849258060620992665185962311391761 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanP6) = N3.frac (564810597950302756621955254267265138558433097490423610351142796291512136360816023175302588130595620470853503849258060620992665185962311391761) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (564810597950302756621955254267265138558433097490423610351142796291512136360816023175302588130595620470853503849258060620992665185962311391761 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (43446969073100212047842711866712702966033315191571046950087907407039395104678155628869429856199663113142577219173696970845589629689408568597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanP6) / (13 : Rat)) = N3.frac (43446969073100212047842711866712702966033315191571046950087907407039395104678155628869429856199663113142577219173696970845589629689408568597) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((600111312845614284866114756171018508393988545044966071705631728390963396476038058730691708977088053830682354031914115940390719935313653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (43446969073100212047842711866712702966033315191571046950087907407039395104678155628869429856199663113142577219173696970845589629689408568597 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanH0) - ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanP6) / (13 : Rat))) = N3.frac (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((600111312845614284866114756171018508393988545044966071705631728390963396476038058730691708977088053830682354031914115940390719935313653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (43446969073100212047842711866712702966033315191571046950087907407039395104678155628869429856199663113142577219173696970845589629689408568597 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (725490060741895541379754629134193926503575557261354189559463247247239819360341562286194362721516267444389167638536376406874755474882253124303394889153366409533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanH0) + ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanP6) / (13 : Rat))) = N3.frac (725490060741895541379754629134193926503575557261354189559463247247239819360341562286194362721516267444389167638536376406874755474882253124303394889153366409533) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33576811561 : Int) * 1099511627776 - (67153623121 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G017082P04AtanUp - q11EdgeS001G017082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((725490060741895541379754629134193926503575557261354189559463247247239819360341562286194362721516267444389167638536376406874755474882253124303394889153366409533 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanH0) + ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P04AtanUp - q11EdgeS001G017082P04AtanDown)) = N3.frac (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P04AtanSeries.lo = N3.frac (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8df6be1642304927
  have hBridge52 : q11EdgeS001G017082P04AtanSeries.hi = N3.frac (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70f710d028b7741b
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanH0) - ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanP6) / (13 : Rat))) = q11EdgeS001G017082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanH0) + ((q11EdgeS001G017082P04AtanDown * q11EdgeS001G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P04AtanUp - q11EdgeS001G017082P04AtanDown)) = q11EdgeS001G017082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_56621861255b5c97 : q11EdgeS001G017082P04AtanShifted.lo = N3.frac (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_070b8794d3cb63e1 : q11EdgeS001G017082P04AtanShifted.hi = N3.frac (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanShifted_exact : atanS q11EdgeS001G017082P04AtanReduced = q11EdgeS001G017082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P04AtanReduced q11EdgeS001G017082P04AtanRatio q11EdgeS001G017082P04AtanIndex q11EdgeS001G017082P04AtanSeries q11EdgeS001G017082P04AtanShifted
    q11EdgeS001G017082P04AtanIndex_exact q11EdgeS001G017082P04AtanRatio_exact q11EdgeS001G017082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P04AtanSeries.lo = N3.frac (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8df6be1642304927
  have hBridge5 : q11EdgeS001G017082P04AtanSeries.hi = N3.frac (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70f710d028b7741b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P04AtanSeries.lo) = N3.frac (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P04AtanSeries.hi) = N3.frac (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P04AtanShifted.lo = N3.frac (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56621861255b5c97
  have hBridge17 : q11EdgeS001G017082P04AtanShifted.hi = N3.frac (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_070b8794d3cb63e1
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P04AtanSeries.lo) = q11EdgeS001G017082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P04AtanSeries.hi) = q11EdgeS001G017082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fe620bdf210bde78 : q11EdgeS001G017082P04AtanPositive.lo = N3.frac (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cca1b3b00b9fce3 : q11EdgeS001G017082P04AtanPositive.hi = N3.frac (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P04AtanPositive_exact : atanP q11EdgeS001G017082P04AtanMagnitude = q11EdgeS001G017082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P04AtanMagnitude q11EdgeS001G017082P04AtanReduced q11EdgeS001G017082P04AtanShifted q11EdgeS001G017082P04AtanPositive
    q11EdgeS001G017082P04AtanReduced_exact q11EdgeS001G017082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P04AtanMagnitude = N3.frac (2068308568308134066539) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (2068308568308134066539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1941984834583134066538 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P04AtanShifted.lo = N3.frac (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56621861255b5c97
  have hBridge24 : q11EdgeS001G017082P04AtanShifted.hi = N3.frac (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_070b8794d3cb63e1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (725490060752712400106599542215931160904808878510773082123797372284966798225443475361204850595233128091504167318605176723210429423214980360032128797739661869373 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P04AtanShifted.hi) = N3.frac (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (725490060741895240292258952549724434953582320942322634948588969659884455251143231503186287301897759379240264174871002328814626601162245164367261141551986032323 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P04AtanShifted.lo) = N3.frac (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P04AtanPositive.lo = N3.frac (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe620bdf210bde78
  have hBridge46 : q11EdgeS001G017082P04AtanPositive.hi = N3.frac (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cca1b3b00b9fce3
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P04AtanShifted.hi) = q11EdgeS001G017082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P04AtanShifted.lo) = q11EdgeS001G017082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P04AtanValue_exact : atanI q11EdgeS001G017082P04AtanArgument = q11EdgeS001G017082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P04AtanArgument q11EdgeS001G017082P04AtanMagnitude q11EdgeS001G017082P04AtanPositive q11EdgeS001G017082P04AtanValue
    q11EdgeS001G017082P04AtanMagnitude_exact q11EdgeS001G017082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P04AtanArgument = N3.frac (2068308568308134066539) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (2068308568308134066539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068308568308134066539 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P04AtanPositive.lo = N3.frac (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe620bdf210bde78
  have hBridge10 : q11EdgeS001G017082P04AtanPositive.hi = N3.frac (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cca1b3b00b9fce3
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1660038516852 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26660386610699404041594775106074537539041917642152516000382119306845747107716630637651365131516214588151277036635053861829726693811797486875245571331337132316365288441380864 rfl
  have hInt13 : (342491190298280978697333059267658491034830319334726756398168749545208995046957473785930857796911885378229261867572169327136215086419392618114140985476957221985067854559307639 : Int) * 1099511627776 < ((1660038516852 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200185582516503227550319270884078083709571376148631873910809972502216324983127316015759252266668943502405170173404859059109029184818060251720421390612419667683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P04AtanPositive.lo) = N3.frac (1660038516852) 1099511627776 := root129_rdn_cert (1660038516852 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1660038516854 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26666702120235639293702443851669967198892717073874687102448175525710169818187521823825737042385824742477488424112684167238340153924956447955566053391556740452188709084725247 rfl
  have hInt17 : (342491190298487299648295257513605148837550527946033767352449696008080045425436092094440938727993992240560186398192058099659840119215898319721109614879789658815138779701057673 : Int) * 1099511627776 ≤ (1660038516854 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 200179267006966992298211602138482654049720576716909702808743916283351902272656424829584880355799333348078958785927228753700415724704901290640100908552200059547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G017082P04AtanPositive.hi) = N3.frac (1660038516854) 1099511627776 := root129_rup_cert (1660038516854 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P04AtanValue.lo = N3.frac (415009629213) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G017082P04AtanValue.hi = N3.frac (830019258427) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660038516852 : Int) * 274877906944 = (415009629213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P04AtanPositive.lo) = q11EdgeS001G017082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660038516854 : Int) * 549755813888 = (830019258427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P04AtanPositive.hi) = q11EdgeS001G017082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P04 : EV := ⟨⟨((-734086072369 : Rat) / 1099511627776), ((-367043035521 : Rat) / 549755813888)⟩, ⟨((1107216241757 : Rat) / 2199023255552), ((1107216243363 : Rat) / 2199023255552)⟩, ⟨((415009629213 : Rat) / 274877906944), ((830019258427 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G017082P04AtU_exact : edge q11EdgeS001G017082P04U q11EdgeS001G017082Y = q11EdgeS001G017082P04 := by
  refine q11Edge082_exact q11EdgeS001G017082P04U q11EdgeS001G017082Y q11EdgeS001G017082P04LogArgument q11EdgeS001G017082P04AtanArgument q11EdgeS001G017082P04LogValue q11EdgeS001G017082P04AtanValue q11EdgeS001G017082P04
    q11EdgeS001G017082P04LogArgument_exact q11EdgeS001G017082P04AtanArgument_exact q11EdgeS001G017082P04LogValue_exact q11EdgeS001G017082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P04U = N3.frac (2068308568308134066539) (1252434383128044805000) := rfl
  have hBridge5 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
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
  have hInt17 : 0 < (1252434383128044805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252434383128044804999 rfl
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (2068308568308134066539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068308568308134066539 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P04LogValue.lo = N3.frac (1107216241757) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082P04LogValue.hi = N3.frac (1107216243363) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1107216241757 : Int) * (2199023255552 : Int) = (1107216241757 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.lo) = N3.frac (1107216241757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1107216243363 : Int) * (2199023255552 : Int) = (1107216243363 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.hi) = N3.frac (1107216243363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P04AtanValue.lo = N3.frac (415009629213) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G017082P04AtanValue.hi = N3.frac (830019258427) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1107216241757 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091807013795 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1091807013795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550826466910298789672724201472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2068308568308134066539 : Int) * (-1091807013795 : Int) * (550826466910298789672724201472000 : Int) = (-451638760314223126119291084181101 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.lo) - (1 : Rat))) = N3.frac (-451638760314223126119291084181101) (550826466910298789672724201472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (415009629213 : Int) * (1075832943184177323579539456 : Int) = (163829893418793729088828125 : Int) * 250486876625608961 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P04AtanValue.lo) = N3.frac (163829893418793729088828125) (1075832943184177323579539456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550826466910298789672724201472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550826466910298789672724201472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-451638760314223126119291084181101 : Int) * 1075832943184177323579539456 + (163829893418793729088828125 : Int) * 550826466910298789672724201472000) * (550826466910298789672724201472000 : Int) = (-367757854883800736825811084181101 : Int) * 550826466910298789672724201472000 * 1075832943184177323579539456 := rfl
  have hBridge57 : ((q11EdgeS001G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P04AtanValue.lo)) = N3.frac (-367757854883800736825811084181101) (550826466910298789672724201472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1107216243363 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091807012189 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1091807012189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2068308568308134066539 : Int) * (-1091807012189 : Int) * (2754132334551493948363621007360000 : Int) = (-2258193798249412069893592110043871 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2258193798249412069893592110043871) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (830019258427 : Int) * (2151665886368354647159078912 : Int) = (327659786837982219845546875 : Int) * 250486876625608961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P04AtanValue.hi) = N3.frac (327659786837982219845546875) (2151665886368354647159078912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (211856333427037996027970846720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2258193798249412069893592110043871 : Int) * 2151665886368354647159078912 + (327659786837982219845546875 : Int) * 2754132334551493948363621007360000) * (211856333427037996027970846720000 : Int) = (-141445328545907294499330162311067 : Int) * 2754132334551493948363621007360000 * 2151665886368354647159078912 := rfl
  have hBridge77 : ((q11EdgeS001G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P04AtanValue.hi)) = N3.frac (-141445328545907294499330162311067) (211856333427037996027970846720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550826466910298789672724201472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-734086072369 : Int) * 550826466910298789672724201472000 ≤ (-367757854883800736825811084181101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376441666128795447726603841306624 rfl
  have hInt80 : (-367757854883800736825811084181101 : Int) * 1099511627776 < ((-734086072369 : Int)+1) * 550826466910298789672724201472000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174384800781503341946120360165375 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P04AtanValue.lo))) = N3.frac (-734086072369) 1099511627776 := root129_rdn_cert (-734086072369 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (211856333427037996027970846720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-734086071042 : Int)-1) * 211856333427037996027970846720000 < (-141445328545907294499330162311067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208461491498641096135220299563007 rfl
  have hInt84 : (-141445328545907294499330162311067 : Int) * 1099511627776 ≤ (-734086071042 : Int) * 211856333427037996027970846720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3394841928396899892750547156992 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P04AtanValue.hi))) = N3.frac (-734086071042) 1099511627776 := root129_rup_cert (-734086071042 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P04.g.lo = N3.frac (-734086072369) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-734086072369 : Int) * 1099511627776 = (-734086072369 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P04AtanValue.lo))) = q11EdgeS001G017082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P04.g.hi = N3.frac (-367043035521) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-734086071042 : Int) * 549755813888 = (-367043035521 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P04AtanValue.hi))) = q11EdgeS001G017082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P04.l.lo = N3.frac (1107216241757) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1107216241757 : Int) * 2199023255552 = (1107216241757 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.lo) = q11EdgeS001G017082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P04.l.hi = N3.frac (1107216243363) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1107216243363 : Int) * 2199023255552 = (1107216243363 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P04LogValue.hi) = q11EdgeS001G017082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P04.a.lo = N3.frac (415009629213) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (415009629213 : Int) * 274877906944 = (415009629213 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G017082P04AtanValue.lo = q11EdgeS001G017082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P04.a.hi = N3.frac (830019258427) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (830019258427 : Int) * 549755813888 = (830019258427 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G017082P04AtanValue.hi = q11EdgeS001G017082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P04_exact : edge (q11EdgeS001G017082X - pinnedEdge 4) q11EdgeS001G017082Y = q11EdgeS001G017082P04 := by
  rw [q11EdgeS001G017082P04U_exact]
  exact q11EdgeS001G017082P04AtU_exact

end Li2Lean.P0.Q11Data
end
