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
def q11EdgeS001G017082P07U : Rat := ((199830709329389658083 : Rat) / 156554297891005600625)
def q11EdgeS001G017082P07LogArgument : Rat := ((40181651230184279907103629171035647234889 : Rat) / 24509248188145720651710251595117000390625)
def q11EdgeS001G017082P07AtanArgument : Rat := ((199830709329389658083 : Rat) / 15790466715625000000)
theorem q11EdgeS001G017082P07U_exact : q11EdgeS001G017082X - pinnedEdge 7 = q11EdgeS001G017082P07U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156554297891005600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (36 : Int) * 1252434383128044805000) * (156554297891005600625 : Int) = (199830709329389658083 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 7) = N3.frac (199830709329389658083) (156554297891005600625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P07U = N3.frac (199830709329389658083) (156554297891005600625) := rfl
  have hInt9 : (156554297891005600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156554297891005600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199830709329389658083 : Int) * 156554297891005600625 = (199830709329389658083 : Int) * 156554297891005600625 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 7) = q11EdgeS001G017082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P07LogArgument_exact : q11EdgeS001G017082P07U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P07LogArgument := by
  have hBridge1 : q11EdgeS001G017082P07U = N3.frac (199830709329389658083) (156554297891005600625) := rfl
  have hInt2 : (156554297891005600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156554297891005600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199830709329389658083 : Int) * (199830709329389658083 : Int) * (24509248188145720651710251595117000390625 : Int) = (39932312391087018932484488546035647234889 : Int) * 156554297891005600625 * 156554297891005600625 := rfl
  have hBridge6 : (q11EdgeS001G017082P07U * q11EdgeS001G017082P07U) = N3.frac (39932312391087018932484488546035647234889) (24509248188145720651710251595117000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07U ^ 2) = (q11EdgeS001G017082P07U * q11EdgeS001G017082P07U) := pow_two q11EdgeS001G017082P07U
  have hBridge8 : (q11EdgeS001G017082P07U ^ 2) = N3.frac (39932312391087018932484488546035647234889) (24509248188145720651710251595117000390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39932312391087018932484488546035647234889 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 24509248188145720651710251595117000390625) * (24509248188145720651710251595117000390625 : Int) = (40181651230184279907103629171035647234889 : Int) * 24509248188145720651710251595117000390625 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P07U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (40181651230184279907103629171035647234889) (24509248188145720651710251595117000390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P07LogArgument = N3.frac (40181651230184279907103629171035647234889) (24509248188145720651710251595117000390625) := rfl
  have hInt23 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40181651230184279907103629171035647234889 : Int) * 24509248188145720651710251595117000390625 = (40181651230184279907103629171035647234889 : Int) * 24509248188145720651710251595117000390625 := rfl
  have hBridge26 : ((q11EdgeS001G017082P07U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P07AtanArgument_exact : q11EdgeS001G017082P07U / q11EdgeS001G017082Y = q11EdgeS001G017082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P07U = N3.frac (199830709329389658083) (156554297891005600625) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (156554297891005600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15790466715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199830709329389658083 : Int) * 250486876625608961 * (15790466715625000000 : Int) = (199830709329389658083 : Int) * 156554297891005600625 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P07U / q11EdgeS001G017082Y) = N3.frac (199830709329389658083) (15790466715625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P07AtanArgument = N3.frac (199830709329389658083) (15790466715625000000) := rfl
  have hInt10 : (15790466715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15790466715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199830709329389658083 : Int) * 15790466715625000000 = (199830709329389658083 : Int) * 15790466715625000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P07U / q11EdgeS001G017082Y) = q11EdgeS001G017082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P07LogK : Int := 1
def q11EdgeS001G017082P07LogDown : Rat := ((901296368041 : Rat) / 1099511627776)
def q11EdgeS001G017082P07LogUp : Rat := ((450648184021 : Rat) / 549755813888)
def q11EdgeS001G017082P07LogY : Rat := ((-198215259735 : Rat) / 2000807995817)
theorem q11EdgeS001G017082P07LogK_exact : logRed q11EdgeS001G017082P07LogArgument = q11EdgeS001G017082P07LogK := by
  have hBridge1 : q11EdgeS001G017082P07LogArgument = N3.frac (40181651230184279907103629171035647234889) (24509248188145720651710251595117000390625) := rfl
  have hInt2 : (24509248188145720651710251595117000390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8514840180113604608710022825019855775991 : Int) * 40181651230184279907103629171035647234889 + (13959642326506198417922677305654551015792 : Int) * 24509248188145720651710251595117000390625 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P07LogArgument.num = (40181651230184279907103629171035647234889 : Int) ∧ q11EdgeS001G017082P07LogArgument.den = (24509248188145720651710251595117000390625 : Nat) := N3.canonical hInt2 (-8514840180113604608710022825019855775991) (13959642326506198417922677305654551015792) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40181651230184279907103629171035647234889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40181651230184279907103629171035647234889 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40181651230184279907103629171035647234889 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24509248188145720651710251595117000390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24509248188145720651710251595117000390625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24509248188145720651710251595117000390625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40181651230184279907103629171035647234889 : Int) * 1 * (24509248188145720651710251595117000390625 : Int) = (40181651230184279907103629171035647234889 : Int) * 24509248188145720651710251595117000390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P07LogArgument / pow2z (0 : Int)) = N3.frac (40181651230184279907103629171035647234889) (24509248188145720651710251595117000390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24509248188145720651710251595117000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24509248188145720651710251595117000390624 rfl
  have hInt41 : (4 : Int) * 24509248188145720651710251595117000390625 < (40181651230184279907103629171035647234889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22507960937969957114469881132638940142166 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G017082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40181651230184279907103629171035647234889 : Int) - (Nat.log2 24509248188145720651710251595117000390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G017082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G017082P07LogDown_exact : rdn (q11EdgeS001G017082P07LogArgument / pow2z q11EdgeS001G017082P07LogK) = q11EdgeS001G017082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogArgument = N3.frac (40181651230184279907103629171035647234889) (24509248188145720651710251595117000390625) := rfl
  have hInt10 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49018496376291441303420503190234000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40181651230184279907103629171035647234889 : Int) * 1 * (49018496376291441303420503190234000781250 : Int) = (40181651230184279907103629171035647234889 : Int) * 24509248188145720651710251595117000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P07LogArgument / pow2z q11EdgeS001G017082P07LogK) = N3.frac (40181651230184279907103629171035647234889) (49018496376291441303420503190234000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49018496376291441303420503190234000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901296368041 : Int) * 49018496376291441303420503190234000781250 ≤ (40181651230184279907103629171035647234889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45034757419886779831923397905136276645614 rfl
  have hInt18 : (40181651230184279907103629171035647234889 : Int) * 1099511627776 < ((901296368041 : Int)+1) * 49018496376291441303420503190234000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3983738956404661471497105285097724135635 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P07LogArgument / pow2z q11EdgeS001G017082P07LogK)) = N3.frac (901296368041) 1099511627776 := root129_rdn_cert (901296368041 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P07LogDown = N3.frac (901296368041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901296368041 : Int) * 1099511627776 = (901296368041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P07LogArgument / pow2z q11EdgeS001G017082P07LogK)) = q11EdgeS001G017082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P07LogUp_exact : rup (q11EdgeS001G017082P07LogArgument / pow2z q11EdgeS001G017082P07LogK) = q11EdgeS001G017082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogArgument = N3.frac (40181651230184279907103629171035647234889) (24509248188145720651710251595117000390625) := rfl
  have hInt10 : (24509248188145720651710251595117000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49018496376291441303420503190234000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40181651230184279907103629171035647234889 : Int) * 1 * (49018496376291441303420503190234000781250 : Int) = (40181651230184279907103629171035647234889 : Int) * 24509248188145720651710251595117000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P07LogArgument / pow2z q11EdgeS001G017082P07LogK) = N3.frac (40181651230184279907103629171035647234889) (49018496376291441303420503190234000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49018496376291441303420503190234000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901296368042 : Int)-1) * 49018496376291441303420503190234000781250 < (40181651230184279907103629171035647234889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45034757419886779831923397905136276645613 rfl
  have hInt18 : (40181651230184279907103629171035647234889 : Int) * 1099511627776 ≤ (901296368042 : Int) * 49018496376291441303420503190234000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3983738956404661471497105285097724135636 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P07LogArgument / pow2z q11EdgeS001G017082P07LogK)) = N3.frac (901296368042) 1099511627776 := root129_rup_cert (901296368042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P07LogUp = N3.frac (450648184021) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901296368042 : Int) * 549755813888 = (450648184021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P07LogArgument / pow2z q11EdgeS001G017082P07LogK)) = q11EdgeS001G017082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P07LogY_exact : logCoordinate q11EdgeS001G017082P07LogDown = q11EdgeS001G017082P07LogY := by
  have hBridge1 : q11EdgeS001G017082P07LogDown = N3.frac (901296368041) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901296368041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-198215259735 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P07LogDown - (1 : Rat)) = N3.frac (-198215259735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901296368041 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2000807995817 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P07LogDown + (1 : Rat)) = N3.frac (2000807995817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-198215259735 : Int) * 1099511627776 * (2000807995817 : Int) = (-198215259735 : Int) * 1099511627776 * (2000807995817 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P07LogDown - (1 : Rat)) / (q11EdgeS001G017082P07LogDown + (1 : Rat))) = N3.frac (-198215259735) (2000807995817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P07LogDown = ((q11EdgeS001G017082P07LogDown - (1 : Rat)) / (q11EdgeS001G017082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P07LogDown = N3.frac (-198215259735) (2000807995817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt23 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-198215259735 : Int) * 2000807995817 = (-198215259735 : Int) * 2000807995817 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P07LogDown = q11EdgeS001G017082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P07LogH0 : Rat := ((79427652252889151490554598088425305802410508452956708133523560481075272979796020591208904731126495866086948558158898691584348 : Rat) / 79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573)
def q11EdgeS001G017082P07LogH1 : Rat := ((19893074107573263145413083072391590548274229423732421441462928865388389221931290013193098190524488237 : Rat) / 59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071)
def q11EdgeS001G017082P07LogH2 : Rat := ((4974854433579865275629988765774691825545040954333647633093231035133490529888 : Rat) / 24699787407305854708176884182812251500351718161067290926506581067926191350065)
def q11EdgeS001G017082P07LogH3 : Rat := ((177641045875503470327139256938551625083729647467031 : Rat) / 1233992108498244520389006899765787559720742572494317)
def q11EdgeS001G017082P07LogH4 : Rat := ((44389162600103964794904404 : Rat) / 396320030976398788660251411)
def q11EdgeS001G017082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P07LogP1 : Rat := ((39289289191813512270225 : Rat) / 4003232636125240289497489)
def q11EdgeS001G017082P07LogP2 : Rat := ((1543648245197954072172255729489756633421550625 : Rat) / 16025871538938240524532557139815422853516137305121)
def q11EdgeS001G017082P07LogP3 : Rat := ((60648842316017871371491665994507850498466353717009313133383517640625 : Rat) / 64155291967028194047212686189122731169744722496278677731185924851756341169)
def q11EdgeS001G017082P07LogP4 : Rat := ((2382849904902722937237797603725693775501897587011468940630881494419972368655796179437890625 : Rat) / 256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641)
def q11EdgeS001G017082P07LogP5 : Rat := ((93620479014408407840227612283162102702088639526830388836966262590521251346615372423495159970192134241728994140625 : Rat) / 1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449)
def q11EdgeS001G017082P07LogP6 : Rat := ((3678282074273199999839137736604010886943209375796253286613199101450714181270117978941960773047807109773434497096987059436920566650390625 : Rat) / 4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561)
theorem q11EdgeS001G017082P07LogH6_exact : hsum (q11EdgeS001G017082P07LogY ^ 2) 6 0 = q11EdgeS001G017082P07LogH6 := by
  have hBridge1 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt2 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge6 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge8 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P07LogH5_exact : hsum (q11EdgeS001G017082P07LogY ^ 2) 5 1 = q11EdgeS001G017082P07LogH5 := by
  have hBridge1 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt2 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge6 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge8 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39289289191813512270225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4003232636125240289497489 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH6)) = q11EdgeS001G017082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 5 0 q11EdgeS001G017082P07LogH6 q11EdgeS001G017082P07LogH5 q11EdgeS001G017082P07LogH6_exact hBridge32
theorem q11EdgeS001G017082P07LogH4_exact : hsum (q11EdgeS001G017082P07LogY ^ 2) 4 2 = q11EdgeS001G017082P07LogH4 := by
  have hBridge1 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt2 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge6 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge8 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogH4 = N3.frac (44389162600103964794904404) (396320030976398788660251411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44035558997377643184472379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39289289191813512270225 : Int) * (1 : Int) * (44035558997377643184472379 : Int) = (39289289191813512270225 : Int) * 4003232636125240289497489 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH5) = N3.frac (39289289191813512270225) (44035558997377643184472379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44035558997377643184472379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396320030976398788660251411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44035558997377643184472379 + (39289289191813512270225 : Int) * 9) * (396320030976398788660251411 : Int) = (44389162600103964794904404 : Int) * 9 * 44035558997377643184472379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH5)) = N3.frac (44389162600103964794904404) (396320030976398788660251411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396320030976398788660251411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396320030976398788660251411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44389162600103964794904404 : Int) * 396320030976398788660251411 = (44389162600103964794904404 : Int) * 396320030976398788660251411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH5)) = q11EdgeS001G017082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 4 1 q11EdgeS001G017082P07LogH5 q11EdgeS001G017082P07LogH4 q11EdgeS001G017082P07LogH5_exact hBridge32
theorem q11EdgeS001G017082P07LogH3_exact : hsum (q11EdgeS001G017082P07LogY ^ 2) 3 3 = q11EdgeS001G017082P07LogH3 := by
  have hBridge1 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt2 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge6 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge8 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogH3 = N3.frac (177641045875503470327139256938551625083729647467031) (1233992108498244520389006899765787559720742572494317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P07LogH4 = N3.frac (44389162600103964794904404) (396320030976398788660251411) := rfl
  have hInt19 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396320030976398788660251411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176284586928320645769858128537969651388677510356331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39289289191813512270225 : Int) * (44389162600103964794904404 : Int) * (176284586928320645769858128537969651388677510356331 : Int) = (193779849597546365325875485797424813578876730100 : Int) * 4003232636125240289497489 * 396320030976398788660251411 := rfl
  have hBridge23 : ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH4) = N3.frac (193779849597546365325875485797424813578876730100) (176284586928320645769858128537969651388677510356331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176284586928320645769858128537969651388677510356331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1233992108498244520389006899765787559720742572494317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176284586928320645769858128537969651388677510356331 + (193779849597546365325875485797424813578876730100 : Int) * 7) * (1233992108498244520389006899765787559720742572494317 : Int) = (177641045875503470327139256938551625083729647467031 : Int) * 7 * 176284586928320645769858128537969651388677510356331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH4)) = N3.frac (177641045875503470327139256938551625083729647467031) (1233992108498244520389006899765787559720742572494317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1233992108498244520389006899765787559720742572494317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1233992108498244520389006899765787559720742572494317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177641045875503470327139256938551625083729647467031 : Int) * 1233992108498244520389006899765787559720742572494317 = (177641045875503470327139256938551625083729647467031 : Int) * 1233992108498244520389006899765787559720742572494317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH4)) = q11EdgeS001G017082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 3 2 q11EdgeS001G017082P07LogH4 q11EdgeS001G017082P07LogH3 q11EdgeS001G017082P07LogH4_exact hBridge32
theorem q11EdgeS001G017082P07LogH2_exact : hsum (q11EdgeS001G017082P07LogY ^ 2) 2 4 = q11EdgeS001G017082P07LogH2 := by
  have hBridge1 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt2 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge6 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge8 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogH2 = N3.frac (4974854433579865275629988765774691825545040954333647633093231035133490529888) (24699787407305854708176884182812251500351718161067290926506581067926191350065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P07LogH3 = N3.frac (177641045875503470327139256938551625083729647467031) (1233992108498244520389006899765787559720742572494317) := rfl
  have hInt19 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1233992108498244520389006899765787559720742572494317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4939957481461170941635376836562450300070343632213458185301316213585238270013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39289289191813512270225 : Int) * (177641045875503470327139256938551625083729647467031 : Int) * (4939957481461170941635376836562450300070343632213458185301316213585238270013 : Int) = (6979390423738866798922385842448305094939464424037889558382964309650451975 : Int) * 4003232636125240289497489 * 1233992108498244520389006899765787559720742572494317 := rfl
  have hBridge23 : ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH3) = N3.frac (6979390423738866798922385842448305094939464424037889558382964309650451975) (4939957481461170941635376836562450300070343632213458185301316213585238270013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4939957481461170941635376836562450300070343632213458185301316213585238270013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24699787407305854708176884182812251500351718161067290926506581067926191350065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4939957481461170941635376836562450300070343632213458185301316213585238270013 + (6979390423738866798922385842448305094939464424037889558382964309650451975 : Int) * 5) * (24699787407305854708176884182812251500351718161067290926506581067926191350065 : Int) = (4974854433579865275629988765774691825545040954333647633093231035133490529888 : Int) * 5 * 4939957481461170941635376836562450300070343632213458185301316213585238270013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH3)) = N3.frac (4974854433579865275629988765774691825545040954333647633093231035133490529888) (24699787407305854708176884182812251500351718161067290926506581067926191350065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24699787407305854708176884182812251500351718161067290926506581067926191350065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24699787407305854708176884182812251500351718161067290926506581067926191350065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4974854433579865275629988765774691825545040954333647633093231035133490529888 : Int) * 24699787407305854708176884182812251500351718161067290926506581067926191350065 = (4974854433579865275629988765774691825545040954333647633093231035133490529888 : Int) * 24699787407305854708176884182812251500351718161067290926506581067926191350065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH3)) = q11EdgeS001G017082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 2 3 q11EdgeS001G017082P07LogH3 q11EdgeS001G017082P07LogH2 q11EdgeS001G017082P07LogH3_exact hBridge32
theorem q11EdgeS001G017082P07LogH1_exact : hsum (q11EdgeS001G017082P07LogY ^ 2) 1 5 = q11EdgeS001G017082P07LogH1 := by
  have hBridge1 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt2 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge6 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge8 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogH1 = N3.frac (19893074107573263145413083072391590548274229423732421441462928865388389221931290013193098190524488237) (59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P07LogH2 = N3.frac (4974854433579865275629988765774691825545040954333647633093231035133490529888) (24699787407305854708176884182812251500351718161067290926506581067926191350065) := rfl
  have hInt19 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24699787407305854708176884182812251500351718161067290926506581067926191350065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19775799010856406185413075462788692291587821753385260119978982956043165904169389213118594755467497357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39289289191813512270225 : Int) * (4974854433579865275629988765774691825545040954333647633093231035133490529888 : Int) * (19775799010856406185413075462788692291587821753385260119978982956043165904169389213118594755467497357 : Int) = (39091698905618986666669203200966085562135890115720440494648636448407772587300266691501145018996960 : Int) * 4003232636125240289497489 * 24699787407305854708176884182812251500351718161067290926506581067926191350065 := rfl
  have hBridge23 : ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH2) = N3.frac (39091698905618986666669203200966085562135890115720440494648636448407772587300266691501145018996960) (19775799010856406185413075462788692291587821753385260119978982956043165904169389213118594755467497357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19775799010856406185413075462788692291587821753385260119978982956043165904169389213118594755467497357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19775799010856406185413075462788692291587821753385260119978982956043165904169389213118594755467497357 + (39091698905618986666669203200966085562135890115720440494648636448407772587300266691501145018996960 : Int) * 3) * (59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071 : Int) = (19893074107573263145413083072391590548274229423732421441462928865388389221931290013193098190524488237 : Int) * 3 * 19775799010856406185413075462788692291587821753385260119978982956043165904169389213118594755467497357 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH2)) = N3.frac (19893074107573263145413083072391590548274229423732421441462928865388389221931290013193098190524488237) (59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19893074107573263145413083072391590548274229423732421441462928865388389221931290013193098190524488237 : Int) * 59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071 = (19893074107573263145413083072391590548274229423732421441462928865388389221931290013193098190524488237 : Int) * 59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH2)) = q11EdgeS001G017082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 1 4 q11EdgeS001G017082P07LogH2 q11EdgeS001G017082P07LogH1 q11EdgeS001G017082P07LogH2_exact hBridge32
theorem q11EdgeS001G017082P07LogH0_exact : hsum (q11EdgeS001G017082P07LogY ^ 2) 0 6 = q11EdgeS001G017082P07LogH0 := by
  have hBridge1 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt2 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge6 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge8 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P07LogH0 = N3.frac (79427652252889151490554598088425305802410508452956708133523560481075272979796020591208904731126495866086948558158898691584348) (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P07LogH1 = N3.frac (19893074107573263145413083072391590548274229423732421441462928865388389221931290013193098190524488237) (59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071) := rfl
  have hInt19 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39289289191813512270225 : Int) * (19893074107573263145413083072391590548274229423732421441462928865388389221931290013193098190524488237 : Int) * (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 : Int) = (260528247175541146272894332384345436851082082216276535150229715319295636293528574934107695076790340607015220758712725947775 : Int) * 4003232636125240289497489 * 59327397032569218556239226388366076874763465260155780359936948868129497712508167639355784266402492071 := rfl
  have hBridge23 : ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH1) = N3.frac (260528247175541146272894332384345436851082082216276535150229715319295636293528574934107695076790340607015220758712725947775) (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 + (260528247175541146272894332384345436851082082216276535150229715319295636293528574934107695076790340607015220758712725947775 : Int) * 1) * (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 : Int) = (79427652252889151490554598088425305802410508452956708133523560481075272979796020591208904731126495866086948558158898691584348 : Int) * 1 * 79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH1)) = N3.frac (79427652252889151490554598088425305802410508452956708133523560481075272979796020591208904731126495866086948558158898691584348) (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79427652252889151490554598088425305802410508452956708133523560481075272979796020591208904731126495866086948558158898691584348 : Int) * 79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 = (79427652252889151490554598088425305802410508452956708133523560481075272979796020591208904731126495866086948558158898691584348 : Int) * 79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P07LogY ^ 2) * q11EdgeS001G017082P07LogH1)) = q11EdgeS001G017082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 0 5 q11EdgeS001G017082P07LogH1 q11EdgeS001G017082P07LogH0 q11EdgeS001G017082P07LogH1_exact hBridge32
theorem q11EdgeS001G017082P07LogP0_exact : (q11EdgeS001G017082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P07LogP0 := by
  have hBridge1 : q11EdgeS001G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P07LogP1_exact : (q11EdgeS001G017082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P07LogP1 := by
  have hBridge1 : q11EdgeS001G017082P07LogP1 = N3.frac (39289289191813512270225) (4003232636125240289497489) := rfl
  have hBridge2 : q11EdgeS001G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt4 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge8 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge10 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39289289191813512270225 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 1 * 4003232636125240289497489 := rfl
  have hBridge15 : (q11EdgeS001G017082P07LogP0 * (q11EdgeS001G017082P07LogY ^ 2)) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39289289191813512270225 : Int) * 4003232636125240289497489 = (39289289191813512270225 : Int) * 4003232636125240289497489 := rfl
  have hBridge19 : (q11EdgeS001G017082P07LogP0 * (q11EdgeS001G017082P07LogY ^ 2)) = q11EdgeS001G017082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 0 q11EdgeS001G017082P07LogP0 q11EdgeS001G017082P07LogP1 q11EdgeS001G017082P07LogP0_exact hBridge19
theorem q11EdgeS001G017082P07LogP2_exact : (q11EdgeS001G017082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P07LogP2 := by
  have hBridge1 : q11EdgeS001G017082P07LogP2 = N3.frac (1543648245197954072172255729489756633421550625) (16025871538938240524532557139815422853516137305121) := rfl
  have hBridge2 : q11EdgeS001G017082P07LogP1 = N3.frac (39289289191813512270225) (4003232636125240289497489) := rfl
  have hBridge3 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt4 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge8 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge10 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge9.trans hBridge8
  have hInt11 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16025871538938240524532557139815422853516137305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39289289191813512270225 : Int) * (39289289191813512270225 : Int) * (16025871538938240524532557139815422853516137305121 : Int) = (1543648245197954072172255729489756633421550625 : Int) * 4003232636125240289497489 * 4003232636125240289497489 := rfl
  have hBridge15 : (q11EdgeS001G017082P07LogP1 * (q11EdgeS001G017082P07LogY ^ 2)) = N3.frac (1543648245197954072172255729489756633421550625) (16025871538938240524532557139815422853516137305121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16025871538938240524532557139815422853516137305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16025871538938240524532557139815422853516137305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1543648245197954072172255729489756633421550625 : Int) * 16025871538938240524532557139815422853516137305121 = (1543648245197954072172255729489756633421550625 : Int) * 16025871538938240524532557139815422853516137305121 := rfl
  have hBridge19 : (q11EdgeS001G017082P07LogP1 * (q11EdgeS001G017082P07LogY ^ 2)) = q11EdgeS001G017082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 1 q11EdgeS001G017082P07LogP1 q11EdgeS001G017082P07LogP2 q11EdgeS001G017082P07LogP1_exact hBridge19
theorem q11EdgeS001G017082P07LogP3_exact : (q11EdgeS001G017082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P07LogP3 := by
  have hBridge1 : q11EdgeS001G017082P07LogP3 = N3.frac (60648842316017871371491665994507850498466353717009313133383517640625) (64155291967028194047212686189122731169744722496278677731185924851756341169) := rfl
  have hBridge2 : q11EdgeS001G017082P07LogP2 = N3.frac (1543648245197954072172255729489756633421550625) (16025871538938240524532557139815422853516137305121) := rfl
  have hBridge3 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt4 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge8 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge10 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge9.trans hBridge8
  have hInt11 : (16025871538938240524532557139815422853516137305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64155291967028194047212686189122731169744722496278677731185924851756341169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1543648245197954072172255729489756633421550625 : Int) * (39289289191813512270225 : Int) * (64155291967028194047212686189122731169744722496278677731185924851756341169 : Int) = (60648842316017871371491665994507850498466353717009313133383517640625 : Int) * 16025871538938240524532557139815422853516137305121 * 4003232636125240289497489 := rfl
  have hBridge15 : (q11EdgeS001G017082P07LogP2 * (q11EdgeS001G017082P07LogY ^ 2)) = N3.frac (60648842316017871371491665994507850498466353717009313133383517640625) (64155291967028194047212686189122731169744722496278677731185924851756341169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64155291967028194047212686189122731169744722496278677731185924851756341169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64155291967028194047212686189122731169744722496278677731185924851756341169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60648842316017871371491665994507850498466353717009313133383517640625 : Int) * 64155291967028194047212686189122731169744722496278677731185924851756341169 = (60648842316017871371491665994507850498466353717009313133383517640625 : Int) * 64155291967028194047212686189122731169744722496278677731185924851756341169 := rfl
  have hBridge19 : (q11EdgeS001G017082P07LogP2 * (q11EdgeS001G017082P07LogY ^ 2)) = q11EdgeS001G017082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 2 q11EdgeS001G017082P07LogP2 q11EdgeS001G017082P07LogP3 q11EdgeS001G017082P07LogP2_exact hBridge19
theorem q11EdgeS001G017082P07LogP4_exact : (q11EdgeS001G017082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P07LogP4 := by
  have hBridge1 : q11EdgeS001G017082P07LogP4 = N3.frac (2382849904902722937237797603725693775501897587011468940630881494419972368655796179437890625) (256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641) := rfl
  have hBridge2 : q11EdgeS001G017082P07LogP3 = N3.frac (60648842316017871371491665994507850498466353717009313133383517640625) (64155291967028194047212686189122731169744722496278677731185924851756341169) := rfl
  have hBridge3 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt4 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge8 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge10 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge9.trans hBridge8
  have hInt11 : (64155291967028194047212686189122731169744722496278677731185924851756341169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60648842316017871371491665994507850498466353717009313133383517640625 : Int) * (39289289191813512270225 : Int) * (256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641 : Int) = (2382849904902722937237797603725693775501897587011468940630881494419972368655796179437890625 : Int) * 64155291967028194047212686189122731169744722496278677731185924851756341169 * 4003232636125240289497489 := rfl
  have hBridge15 : (q11EdgeS001G017082P07LogP3 * (q11EdgeS001G017082P07LogY ^ 2)) = N3.frac (2382849904902722937237797603725693775501897587011468940630881494419972368655796179437890625) (256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2382849904902722937237797603725693775501897587011468940630881494419972368655796179437890625 : Int) * 256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641 = (2382849904902722937237797603725693775501897587011468940630881494419972368655796179437890625 : Int) * 256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641 := rfl
  have hBridge19 : (q11EdgeS001G017082P07LogP3 * (q11EdgeS001G017082P07LogY ^ 2)) = q11EdgeS001G017082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 3 q11EdgeS001G017082P07LogP3 q11EdgeS001G017082P07LogP4 q11EdgeS001G017082P07LogP3_exact hBridge19
theorem q11EdgeS001G017082P07LogP5_exact : (q11EdgeS001G017082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P07LogP5 := by
  have hBridge1 : q11EdgeS001G017082P07LogP5 = N3.frac (93620479014408407840227612283162102702088639526830388836966262590521251346615372423495159970192134241728994140625) (1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449) := rfl
  have hBridge2 : q11EdgeS001G017082P07LogP4 = N3.frac (2382849904902722937237797603725693775501897587011468940630881494419972368655796179437890625) (256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641) := rfl
  have hBridge3 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt4 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge8 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge10 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge9.trans hBridge8
  have hInt11 : (256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382849904902722937237797603725693775501897587011468940630881494419972368655796179437890625 : Int) * (39289289191813512270225 : Int) * (1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449 : Int) = (93620479014408407840227612283162102702088639526830388836966262590521251346615372423495159970192134241728994140625 : Int) * 256828558582550729680689291724528471319322360433574806752973804623937219534667392378163568252824641 * 4003232636125240289497489 := rfl
  have hBridge15 : (q11EdgeS001G017082P07LogP4 * (q11EdgeS001G017082P07LogY ^ 2)) = N3.frac (93620479014408407840227612283162102702088639526830388836966262590521251346615372423495159970192134241728994140625) (1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93620479014408407840227612283162102702088639526830388836966262590521251346615372423495159970192134241728994140625 : Int) * 1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449 = (93620479014408407840227612283162102702088639526830388836966262590521251346615372423495159970192134241728994140625 : Int) * 1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449 := rfl
  have hBridge19 : (q11EdgeS001G017082P07LogP4 * (q11EdgeS001G017082P07LogY ^ 2)) = q11EdgeS001G017082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 4 q11EdgeS001G017082P07LogP4 q11EdgeS001G017082P07LogP5 q11EdgeS001G017082P07LogP4_exact hBridge19
theorem q11EdgeS001G017082P07LogP6_exact : (q11EdgeS001G017082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P07LogP6 := by
  have hBridge1 : q11EdgeS001G017082P07LogP6 = N3.frac (3678282074273199999839137736604010886943209375796253286613199101450714181270117978941960773047807109773434497096987059436920566650390625) (4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561) := rfl
  have hBridge2 : q11EdgeS001G017082P07LogP5 = N3.frac (93620479014408407840227612283162102702088639526830388836966262590521251346615372423495159970192134241728994140625) (1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449) := rfl
  have hBridge3 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hInt4 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge8 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge10 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge9.trans hBridge8
  have hInt11 : (1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93620479014408407840227612283162102702088639526830388836966262590521251346615372423495159970192134241728994140625 : Int) * (39289289191813512270225 : Int) * (4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561 : Int) = (3678282074273199999839137736604010886943209375796253286613199101450714181270117978941960773047807109773434497096987059436920566650390625 : Int) * 1028144467606670264211450698130402082669602939879745864913939360594233471993538857354218143325320850980258874511690726826449 * 4003232636125240289497489 := rfl
  have hBridge15 : (q11EdgeS001G017082P07LogP5 * (q11EdgeS001G017082P07LogY ^ 2)) = N3.frac (3678282074273199999839137736604010886943209375796253286613199101450714181270117978941960773047807109773434497096987059436920566650390625) (4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3678282074273199999839137736604010886943209375796253286613199101450714181270117978941960773047807109773434497096987059436920566650390625 : Int) * 4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561 = (3678282074273199999839137736604010886943209375796253286613199101450714181270117978941960773047807109773434497096987059436920566650390625 : Int) * 4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561 := rfl
  have hBridge19 : (q11EdgeS001G017082P07LogP5 * (q11EdgeS001G017082P07LogY ^ 2)) = q11EdgeS001G017082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07LogY ^ 2) 5 q11EdgeS001G017082P07LogP5 q11EdgeS001G017082P07LogP6 q11EdgeS001G017082P07LogP5_exact hBridge19
def q11EdgeS001G017082P07LogPositive : QI := ⟨((543554492411 : Rat) / 1099511627776), ((271777246207 : Rat) / 549755813888)⟩
theorem q11EdgeS001G017082P07LogPositive_exact : logPos q11EdgeS001G017082P07LogArgument q11EdgeS001G017082P07LogK = q11EdgeS001G017082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P07LogArgument q11EdgeS001G017082P07LogK q11EdgeS001G017082P07LogDown q11EdgeS001G017082P07LogUp q11EdgeS001G017082P07LogY q11EdgeS001G017082P07LogH0 q11EdgeS001G017082P07LogP6 q11EdgeS001G017082P07LogPositive
    q11EdgeS001G017082P07LogDown_exact q11EdgeS001G017082P07LogUp_exact q11EdgeS001G017082P07LogY_exact q11EdgeS001G017082P07LogH0_exact q11EdgeS001G017082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P07LogDown = N3.frac (901296368041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P07LogUp = N3.frac (450648184021) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082P07LogY = N3.frac (-198215259735) (2000807995817) := rfl
  have hBridge7 : q11EdgeS001G017082P07LogH0 = N3.frac (79427652252889151490554598088425305802410508452956708133523560481075272979796020591208904731126495866086948558158898691584348) (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573) := rfl
  have hBridge8 : q11EdgeS001G017082P07LogP6 = N3.frac (3678282074273199999839137736604010886943209375796253286613199101450714181270117978941960773047807109773434497096987059436920566650390625) (4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901296368041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901296368040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2000807995817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000807995816 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-198215259735 : Int) * 1 < (0 : Int) * 2000807995817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198215259734 rfl
  have hBridge16 : q11EdgeS001G017082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082P07LogY) = N3.frac (198215259735) (2000807995817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-198215259735) (2000807995817))
  have hInt18 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-198215259735 : Int) * (79427652252889151490554598088425305802410508452956708133523560481075272979796020591208904731126495866086948558158898691584348 : Int) * (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 : Int) = (-15743772721447681066864042059295756486771601522096226931396959601498316785776295628805881308925108717236828286549049857553943197480627780 : Int) * 2000807995817 * 79167124005713610344281703756040960365559426370740431598373330765755977343502492016274797036049705525479933337400185965636573 := rfl
  have hBridge22 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0) = N3.frac (-15743772721447681066864042059295756486771601522096226931396959601498316785776295628805881308925108717236828286549049857553943197480627780) (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15743772721447681066864042059295756486771601522096226931396959601498316785776295628805881308925108717236828286549049857553943197480627780 : Int) * (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 : Int) = (-31487545442895362133728084118591512973543203044192453862793919202996633571552591257611762617850217434473656573098099715107886394961255560 : Int) * 1 * 158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) = N3.frac (-31487545442895362133728084118591512973543203044192453862793919202996633571552591257611762617850217434473656573098099715107886394961255560) (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8235128605934247428730149900845601638452757023311313821852009420271512210467421776847179441108434126916216993094789470817848206603092963608727662388691997315337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198215259735 : Int) * (3678282074273199999839137736604010886943209375796253286613199101450714181270117978941960773047807109773434497096987059436920566650390625 : Int) * (8235128605934247428730149900845601638452757023311313821852009420271512210467421776847179441108434126916216993094789470817848206603092963608727662388691997315337 : Int) = (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375 : Int) * 2000807995817 * 4115901487374632323750323324923333026760718206970083127220536473982019404727594525223163511999615704060864152473092980742178232517875033601924286561 := rfl
  have hBridge32 : ((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) = N3.frac (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375) (8235128605934247428730149900845601638452757023311313821852009420271512210467421776847179441108434126916216993094789470817848206603092963608727662388691997315337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2000807995817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-198215259735 : Int) * (-198215259735 : Int) * (4003232636125240289497489 : Int) = (39289289191813512270225 : Int) * 2000807995817 * 2000807995817 := rfl
  have hBridge37 : (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) = N3.frac (39289289191813512270225) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082P07LogY ^ 2) = (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogY) := pow_two q11EdgeS001G017082P07LogY
  have hBridge39 : (q11EdgeS001G017082P07LogY ^ 2) = N3.frac (39289289191813512270225) (4003232636125240289497489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4003232636125240289497489 - (39289289191813512270225 : Int) * 1) * (4003232636125240289497489 : Int) = (3963943346933426777227264 : Int) * 1 * 4003232636125240289497489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2)) = N3.frac (3963943346933426777227264) (4003232636125240289497489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8235128605934247428730149900845601638452757023311313821852009420271512210467421776847179441108434126916216993094789470817848206603092963608727662388691997315337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4003232636125240289497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8154305836252919211997142379532409796177425843705429226874132339563925584240646133888108066917334713532981619018570186870717544611288316184761504576592949542912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3963943346933426777227264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375 : Int) * 4003232636125240289497489 * (8154305836252919211997142379532409796177425843705429226874132339563925584240646133888108066917334713532981619018570186870717544611288316184761504576592949542912 : Int) = (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375 : Int) * 8235128605934247428730149900845601638452757023311313821852009420271512210467421776847179441108434126916216993094789470817848206603092963608727662388691997315337 * (3963943346933426777227264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))) = N3.frac (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375) (8154305836252919211997142379532409796177425843705429226874132339563925584240646133888108066917334713532981619018570186870717544611288316184761504576592949542912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8154305836252919211997142379532409796177425843705429226874132339563925584240646133888108066917334713532981619018570186870717544611288316184761504576592949542912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375 : Int) * (4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456 : Int) = (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375 : Int) * 1 * 8154305836252919211997142379532409796177425843705429226874132339563925584240646133888108066917334713532981619018570186870717544611288316184761504576592949542912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2)))) = N3.frac (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375) (4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G017082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G017082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G017082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450648184021 : Int) * 1099511627776 - (901296368041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G017082P07LogUp - q11EdgeS001G017082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901296368041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901296368041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901296368041 : Int) = (1 : Int) * 1099511627776 * (901296368041 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082P07LogUp - q11EdgeS001G017082P07LogDown) / q11EdgeS001G017082P07LogDown) = N3.frac (1) (901296368041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31487545442895362133728084118591512973543203044192453862793919202996633571552591257611762617850217434473656573098099715107886394961255560 : Int) * 4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456 - (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375 : Int) * 158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141) * (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) = (-62407423134870645940933581664990925619995611507744123291954794634450938443635577125840150909646617009801195007192586281343295384675829199884780268318168418590795 : Int) * 158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 * 4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) = N3.frac (-62407423134870645940933581664990925619995611507744123291954794634450938443635577125840150909646617009801195007192586281343295384675829199884780268318168418590795) (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62407423134870645940933581664990925619995611507744123291954794634450938443635577125840150909646617009801195007192586281343295384675829199884780268318168418590795 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112) * (149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 : Int) = (74005002836363195395175919172678027413606685702190512532966885745727182206287686836913786531168099030421549693097962525900869068077943397789999892595918791611119692841349291577 : Int) * 313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) + ((q11EdgeS001G017082P07LogK : Rat) * L2.lo)) = N3.frac (74005002836363195395175919172678027413606685702190512532966885745727182206287686836913786531168099030421549693097962525900869068077943397789999892595918791611119692841349291577) (149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31487545442895362133728084118591512973543203044192453862793919202996633571552591257611762617850217434473656573098099715107886394961255560 : Int) * 4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456 + (729091636730656899317716644679404034798215966617941567645882658373321926741704307390074015119852473835920975845088393472223092967170556673583984375 : Int) * 158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141) * (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) = (-62407423134758365828877060502495997256714983286385198033095631633033472514246085549121928446308545611472737726221854451063151772081106843567836002590436484997045 : Int) * 158398214716467757569821555058586435015574887548853340956670921806775042923541280818227820004027063211228536247854430131188402456726215141 * 4077152918126459605998571189766204898088712921852714613437066169781962792120323066944054033458667356766490809509285093435358772305644158092380752288296474771456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) = N3.frac (-62407423134758365828877060502495997256714983286385198033095631633033472514246085549121928446308545611472737726221854451063151772081106843567836002590436484997045) (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901296368041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62407423134758365828877060502495997256714983286385198033095631633033472514246085549121928446308545611472737726221854451063151772081106843567836002590436484997045 : Int) * 901296368041 + (1 : Int) * 313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112) * (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) = (-62407423134410044471077628857618767168762347329966062856053095849758342165602618264342098159142982420384266263928784983841911284359035200346779926171131510284213 : Int) * 313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 * 901296368041 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) + ((q11EdgeS001G017082P07LogUp - q11EdgeS001G017082P07LogDown) / q11EdgeS001G017082P07LogDown)) = N3.frac (-62407423134410044471077628857618767168762347329966062856053095849758342165602618264342098159142982420384266263928784983841911284359035200346779926171131510284213) (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62407423134410044471077628857618767168762347329966062856053095849758342165602618264342098159142982420384266263928784983841911284359035200346779926171131510284213 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112) * (149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 : Int) = (74005002836582827291275912679141982263276692530207775093360471751736882649206279746045439308600015966137997954282711501641494398358728458545025263963645836899060346607122506183 : Int) * 313940774695737389661889981611997777152830894982659025234654095073211134993264876154692160576317386471019792332214952194522625467534600173113317926198828557402112 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) + ((q11EdgeS001G017082P07LogUp - q11EdgeS001G017082P07LogDown) / q11EdgeS001G017082P07LogDown)) + ((q11EdgeS001G017082P07LogK : Rat) * L2.hi)) = N3.frac (74005002836582827291275912679141982263276692530207775093360471751736882649206279746045439308600015966137997954282711501641494398358728458545025263963645836899060346607122506183) (149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543554492411 : Int) * 149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 ≤ (74005002836363195395175919172678027413606685702190512532966885745727182206287686836913786531168099030421549693097962525900869068077943397789999892595918791611119692841349291577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100143817767294986141425092148864702995361062565381236400692199076308037388895988325932526282124117966868113964374009370183356097921283817306487805895448241961094102011716042752 rfl
  have hInt115 : (74005002836363195395175919172678027413606685702190512532966885745727182206287686836913786531168099030421549693097962525900869068077943397789999892595918791611119692841349291577 : Int) * 1099511627776 < ((543554492411 : Int)+1) * 149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49554809082707965319360764866743978279449201536915128018603157232252875216992796156399779900888551821025082299995455596839837961228744494000140386147297614038905897988283957247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) + ((q11EdgeS001G017082P07LogK : Rat) * L2.lo))) = N3.frac (543554492411) 1099511627776 := root129_rdn_cert (543554492411 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543554492414 : Int)-1) * 149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 < (74005002836582827291275912679141982263276692530207775093360471751736882649206279746045439308600015966137997954282711501641494398358728458545025263963645836899060346607122506183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42234387659722249575066352748885924364035374766721764259681738898756473951953219360666340921712758823609866018158771505300573265562228839401698459612455374852025528714954539007 rfl
  have hInt119 : (74005002836582827291275912679141982263276692530207775093360471751736882649206279746045439308600015966137997954282711501641494398358728458545025263963645836899060346607122506183 : Int) * 1099511627776 ≤ (543554492414 : Int) * 149698626850002951460785857015608681274810264102296364419295356308560912605888784482332306183012669787893196264369464967023194059150028311306628192042745856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107464239190280701885719504266722756910774889335574600159613617409804438653935565121665965261299910964283330246210693461722620793587799471904929732430290481147974471285045460992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) + ((q11EdgeS001G017082P07LogUp - q11EdgeS001G017082P07LogDown) / q11EdgeS001G017082P07LogDown)) + ((q11EdgeS001G017082P07LogK : Rat) * L2.hi))) = N3.frac (543554492414) 1099511627776 := root129_rup_cert (543554492414 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082P07LogPositive.lo = N3.frac (543554492411) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G017082P07LogPositive.hi = N3.frac (271777246207) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543554492411 : Int) * 1099511627776 = (543554492411 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) + ((q11EdgeS001G017082P07LogK : Rat) * L2.lo))) = q11EdgeS001G017082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543554492414 : Int) * 549755813888 = (271777246207 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082P07LogY * q11EdgeS001G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P07LogY) * q11EdgeS001G017082P07LogP6) / ((1 : Rat) - (q11EdgeS001G017082P07LogY ^ 2))))) + ((q11EdgeS001G017082P07LogUp - q11EdgeS001G017082P07LogDown) / q11EdgeS001G017082P07LogDown)) + ((q11EdgeS001G017082P07LogK : Rat) * L2.hi))) = q11EdgeS001G017082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082P07LogValue : QI := ⟨((543554492411 : Rat) / 1099511627776), ((271777246207 : Rat) / 549755813888)⟩
theorem q11EdgeS001G017082P07LogValue_exact : logI q11EdgeS001G017082P07LogArgument = q11EdgeS001G017082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P07LogArgument q11EdgeS001G017082P07LogK q11EdgeS001G017082P07LogPositive q11EdgeS001G017082P07LogValue q11EdgeS001G017082P07LogK_exact q11EdgeS001G017082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P07LogArgument = N3.frac (40181651230184279907103629171035647234889) (24509248188145720651710251595117000390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24509248188145720651710251595117000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24509248188145720651710251595117000390624 rfl
  have hInt7 : (0 : Int) * 24509248188145720651710251595117000390625 < (40181651230184279907103629171035647234889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40181651230184279907103629171035647234888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P07LogPositive.lo = N3.frac (543554492411) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082P07LogPositive.hi = N3.frac (271777246207) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G017082P07LogValue.lo = N3.frac (543554492411) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082P07LogValue.hi = N3.frac (271777246207) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543554492411 : Int) * 1099511627776 = (543554492411 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082P07LogPositive.lo = q11EdgeS001G017082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271777246207 : Int) * 549755813888 = (271777246207 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G017082P07LogPositive.hi = q11EdgeS001G017082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P07AtanMagnitude : Rat := ((199830709329389658083 : Rat) / 15790466715625000000)
def q11EdgeS001G017082P07AtanReduced : Rat := ((15790466715625000000 : Rat) / 199830709329389658083)
def q11EdgeS001G017082P07AtanRatio : Rat := ((15790466715625000000 : Rat) / 199830709329389658083)
def q11EdgeS001G017082P07AtanDown : Rat := ((86882550835 : Rat) / 1099511627776)
def q11EdgeS001G017082P07AtanUp : Rat := ((21720637709 : Rat) / 274877906944)
def q11EdgeS001G017082P07AtanIndex : Nat := 0
theorem q11EdgeS001G017082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P07AtanArgument = q11EdgeS001G017082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P07AtanArgument = N3.frac (199830709329389658083) (15790466715625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15790466715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15790466715624999999 rfl
  have hInt5 : (0 : Int) * 15790466715625000000 ≤ (199830709329389658083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199830709329389658083 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P07AtanMagnitude = N3.frac (199830709329389658083) (15790466715625000000) := rfl
  have hInt8 : (15790466715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15790466715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199830709329389658083 : Int) * 15790466715625000000 = (199830709329389658083 : Int) * 15790466715625000000 := rfl
  have hBridge11 : q11EdgeS001G017082P07AtanArgument = q11EdgeS001G017082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P07AtanMagnitude = q11EdgeS001G017082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P07AtanMagnitude = N3.frac (199830709329389658083) (15790466715625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15790466715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15790466715624999999 rfl
  have hInt5 : (1 : Int) * 15790466715625000000 < (199830709329389658083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184040242613764658082 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15790466715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15790466715625000000 * (199830709329389658083 : Int) = (15790466715625000000 : Int) * 1 * (199830709329389658083 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P07AtanMagnitude) = N3.frac (15790466715625000000) (199830709329389658083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P07AtanReduced = N3.frac (15790466715625000000) (199830709329389658083) := rfl
  have hInt14 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15790466715625000000 : Int) * 199830709329389658083 = (15790466715625000000 : Int) * 199830709329389658083 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P07AtanMagnitude) = q11EdgeS001G017082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P07AtanIndex_exact : atIdx q11EdgeS001G017082P07AtanReduced = q11EdgeS001G017082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P07AtanReduced = N3.frac (15790466715625000000) (199830709329389658083) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (199830709329389658083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199830709329389658082 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15790466715625000000 : Int) * 8 < (1 : Int) * 199830709329389658083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73506975604389658082 rfl
  have hBridge13 : q11EdgeS001G017082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P07AtanIndex]
theorem q11EdgeS001G017082P07AtanRatio_exact : (q11EdgeS001G017082P07AtanReduced - (q11EdgeS001G017082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P07AtanReduced * ((q11EdgeS001G017082P07AtanIndex : Rat) / 4)) = q11EdgeS001G017082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P07AtanReduced = N3.frac (15790466715625000000) (199830709329389658083) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15790466715625000000 : Int) * 1 - (0 : Int) * 199830709329389658083) * (199830709329389658083 : Int) = (15790466715625000000 : Int) * 199830709329389658083 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P07AtanReduced - ((q11EdgeS001G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (15790466715625000000) (199830709329389658083) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15790466715625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 199830709329389658083 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P07AtanReduced * ((q11EdgeS001G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P07AtanReduced * ((q11EdgeS001G017082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15790466715625000000 : Int) * 1 * (199830709329389658083 : Int) = (15790466715625000000 : Int) * 199830709329389658083 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P07AtanReduced - ((q11EdgeS001G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P07AtanReduced * ((q11EdgeS001G017082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15790466715625000000) (199830709329389658083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P07AtanRatio = N3.frac (15790466715625000000) (199830709329389658083) := rfl
  have hInt35 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (199830709329389658083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15790466715625000000 : Int) * 199830709329389658083 = (15790466715625000000 : Int) * 199830709329389658083 := rfl
  have hBridge38 : ((q11EdgeS001G017082P07AtanReduced - ((q11EdgeS001G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P07AtanReduced * ((q11EdgeS001G017082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P07AtanDown_exact : rdn q11EdgeS001G017082P07AtanRatio = q11EdgeS001G017082P07AtanDown := by
  have hBridge1 : q11EdgeS001G017082P07AtanRatio = N3.frac (15790466715625000000) (199830709329389658083) := rfl
  have hInt2 : 0 < (199830709329389658083 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86882550835 : Int) * 199830709329389658083 ≤ (15790466715625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134786515280483850695 rfl
  have hInt4 : (15790466715625000000 : Int) * 1099511627776 < ((86882550835 : Int)+1) * 199830709329389658083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65044194048905807387 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P07AtanRatio) = N3.frac (86882550835) 1099511627776 := root129_rdn_cert (86882550835 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86882550835 : Int) * 1099511627776 = (86882550835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P07AtanRatio) = q11EdgeS001G017082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P07AtanUp_exact : rup q11EdgeS001G017082P07AtanRatio = q11EdgeS001G017082P07AtanUp := by
  have hBridge1 : q11EdgeS001G017082P07AtanRatio = N3.frac (15790466715625000000) (199830709329389658083) := rfl
  have hInt2 : 0 < (199830709329389658083 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86882550836 : Int)-1) * 199830709329389658083 < (15790466715625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134786515280483850694 rfl
  have hInt4 : (15790466715625000000 : Int) * 1099511627776 ≤ (86882550836 : Int) * 199830709329389658083 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65044194048905807388 rfl
  have hBridge5 : (rup q11EdgeS001G017082P07AtanRatio) = N3.frac (86882550836) 1099511627776 := root129_rup_cert (86882550836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P07AtanUp = N3.frac (21720637709) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86882550836 : Int) * 274877906944 = (21720637709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P07AtanRatio) = q11EdgeS001G017082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P07AtanH0 : Rat := ((1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G017082P07AtanH1 : Rat := ((491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G017082P07AtanH2 : Rat := ((1218990433450000157323011375172792175317210668472867531365536668086061340893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G017082P07AtanH3 : Rat := ((143989575278735118554003308370263238469878590650799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G017082P07AtanH4 : Rat := ((13230246817004553688992911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G017082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P07AtanP1 : Rat := ((7548577639596359197225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G017082P07AtanP2 : Rat := ((56981024381014141723324895995664846447700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G017082P07AtanP3 : Rat := ((430125686523818324312386980734370713867312825749028012672130765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G017082P07AtanP4 : Rat := ((3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G017082P07AtanP5 : Rat := ((24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G017082P07AtanP6 : Rat := ((185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G017082P07AtanH6_exact : hsum (-q11EdgeS001G017082P07AtanDown ^ 2) 6 0 = q11EdgeS001G017082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge8 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (-7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P07AtanH5_exact : hsum (-q11EdgeS001G017082P07AtanDown ^ 2) 5 1 = q11EdgeS001G017082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge8 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (-7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7548577639596359197225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH6)) = q11EdgeS001G017082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P07AtanDown ^ 2) 5 0 q11EdgeS001G017082P07AtanH6 q11EdgeS001G017082P07AtanH5 q11EdgeS001G017082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_08740253d2e3a77c : q11EdgeS001G017082P07AtanH4 = N3.frac (13230246817004553688992911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanH4_exact : hsum (-q11EdgeS001G017082P07AtanDown ^ 2) 4 2 = q11EdgeS001G017082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge8 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (-7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P07AtanH4 = N3.frac (13230246817004553688992911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08740253d2e3a77c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7548577639596359197225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7548577639596359197225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH5) = N3.frac (-7548577639596359197225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7548577639596359197225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13230246817004553688992911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH5)) = N3.frac (13230246817004553688992911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13230246817004553688992911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13230246817004553688992911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH5)) = q11EdgeS001G017082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P07AtanDown ^ 2) 4 1 q11EdgeS001G017082P07AtanH5 q11EdgeS001G017082P07AtanH4 q11EdgeS001G017082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_63e4bf0d96f0b51a : q11EdgeS001G017082P07AtanH3 = N3.frac (143989575278735118554003308370263238469878590650799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanH3_exact : hsum (-q11EdgeS001G017082P07AtanDown ^ 2) 3 3 = q11EdgeS001G017082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge8 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (-7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P07AtanH3 = N3.frac (143989575278735118554003308370263238469878590650799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63e4bf0d96f0b51a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P07AtanH4 = N3.frac (13230246817004553688992911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08740253d2e3a77c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7548577639596359197225 : Int) * (13230246817004553688992911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-99869545289181478308784295521254353722675871975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH4) = N3.frac (-99869545289181478308784295521254353722675871975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-99869545289181478308784295521254353722675871975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143989575278735118554003308370263238469878590650799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH4)) = N3.frac (143989575278735118554003308370263238469878590650799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143989575278735118554003308370263238469878590650799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143989575278735118554003308370263238469878590650799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH4)) = q11EdgeS001G017082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P07AtanDown ^ 2) 3 2 q11EdgeS001G017082P07AtanH4 q11EdgeS001G017082P07AtanH3 q11EdgeS001G017082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a72d5e97e93def58 : q11EdgeS001G017082P07AtanH2 = N3.frac (1218990433450000157323011375172792175317210668472867531365536668086061340893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanH2_exact : hsum (-q11EdgeS001G017082P07AtanDown ^ 2) 2 4 = q11EdgeS001G017082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge8 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (-7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P07AtanH2 = N3.frac (1218990433450000157323011375172792175317210668472867531365536668086061340893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a72d5e97e93def58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P07AtanH3 = N3.frac (143989575278735118554003308370263238469878590650799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63e4bf0d96f0b51a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7548577639596359197225 : Int) * (143989575278735118554003308370263238469878590650799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1086916488284036615642758568410071230247134412387281322547285881944832775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH3) = N3.frac (-1086916488284036615642758568410071230247134412387281322547285881944832775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1086916488284036615642758568410071230247134412387281322547285881944832775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218990433450000157323011375172792175317210668472867531365536668086061340893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH3)) = N3.frac (1218990433450000157323011375172792175317210668472867531365536668086061340893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218990433450000157323011375172792175317210668472867531365536668086061340893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218990433450000157323011375172792175317210668472867531365536668086061340893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH3)) = q11EdgeS001G017082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P07AtanDown ^ 2) 2 3 q11EdgeS001G017082P07AtanH3 q11EdgeS001G017082P07AtanH2 q11EdgeS001G017082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8650139d8c23b4e5 : q11EdgeS001G017082P07AtanH1 = N3.frac (491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanH1_exact : hsum (-q11EdgeS001G017082P07AtanDown ^ 2) 1 5 = q11EdgeS001G017082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge8 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (-7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P07AtanH1 = N3.frac (491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8650139d8c23b4e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P07AtanH2 = N3.frac (1218990433450000157323011375172792175317210668472867531365536668086061340893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a72d5e97e93def58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7548577639596359197225 : Int) * (1218990433450000157323011375172792175317210668472867531365536668086061340893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1840328785764508993686432529553850708902250764244092667890341225129585304171672182018811308924385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH2) = N3.frac (-1840328785764508993686432529553850708902250764244092667890341225129585304171672182018811308924385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1840328785764508993686432529553850708902250764244092667890341225129585304171672182018811308924385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH2)) = N3.frac (491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH2)) = q11EdgeS001G017082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P07AtanDown ^ 2) 1 4 q11EdgeS001G017082P07AtanH2 q11EdgeS001G017082P07AtanH1 q11EdgeS001G017082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_17c8e502b64f1218 : q11EdgeS001G017082P07AtanH0 = N3.frac (1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanH0_exact : hsum (-q11EdgeS001G017082P07AtanDown ^ 2) 0 6 = q11EdgeS001G017082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge8 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (-7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P07AtanH0 = N3.frac (1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_17c8e502b64f1218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P07AtanH1 = N3.frac (491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8650139d8c23b4e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7548577639596359197225 : Int) * (491572676511965720039563581595612687764322493900142697189876270181803171351156294873285430773424671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3710674514154758836967604337260907108122159046496487005374947208480182759843321168344507427786893829555859616661569737975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH1) = N3.frac (-3710674514154758836967604337260907108122159046496487005374947208480182759843321168344507427786893829555859616661569737975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3710674514154758836967604337260907108122159046496487005374947208480182759843321168344507427786893829555859616661569737975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH1)) = N3.frac (1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P07AtanDown ^ 2)) * q11EdgeS001G017082P07AtanH1)) = q11EdgeS001G017082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P07AtanDown ^ 2) 0 5 q11EdgeS001G017082P07AtanH1 q11EdgeS001G017082P07AtanH0 q11EdgeS001G017082P07AtanH1_exact hBridge33
theorem q11EdgeS001G017082P07AtanP0_exact : (q11EdgeS001G017082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a23d35ac15b6467 : q11EdgeS001G017082P07AtanP1 = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanP1_exact : (q11EdgeS001G017082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P07AtanP1 = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a23d35ac15b6467
  have hBridge2 : q11EdgeS001G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge10 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7548577639596359197225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P07AtanP0 * (q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7548577639596359197225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7548577639596359197225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P07AtanP0 * (q11EdgeS001G017082P07AtanDown ^ 2)) = q11EdgeS001G017082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07AtanDown ^ 2) 0 q11EdgeS001G017082P07AtanP0 q11EdgeS001G017082P07AtanP1 q11EdgeS001G017082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36e67267ab9abc3a : q11EdgeS001G017082P07AtanP2 = N3.frac (56981024381014141723324895995664846447700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanP2_exact : (q11EdgeS001G017082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P07AtanP2 = N3.frac (56981024381014141723324895995664846447700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36e67267ab9abc3a
  have hBridge2 : q11EdgeS001G017082P07AtanP1 = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a23d35ac15b6467
  have hBridge3 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge10 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7548577639596359197225 : Int) * (7548577639596359197225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (56981024381014141723324895995664846447700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P07AtanP1 * (q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (56981024381014141723324895995664846447700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56981024381014141723324895995664846447700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (56981024381014141723324895995664846447700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P07AtanP1 * (q11EdgeS001G017082P07AtanDown ^ 2)) = q11EdgeS001G017082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07AtanDown ^ 2) 1 q11EdgeS001G017082P07AtanP1 q11EdgeS001G017082P07AtanP2 q11EdgeS001G017082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f7647e9b5872f9f3 : q11EdgeS001G017082P07AtanP3 = N3.frac (430125686523818324312386980734370713867312825749028012672130765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanP3_exact : (q11EdgeS001G017082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P07AtanP3 = N3.frac (430125686523818324312386980734370713867312825749028012672130765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7647e9b5872f9f3
  have hBridge2 : q11EdgeS001G017082P07AtanP2 = N3.frac (56981024381014141723324895995664846447700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36e67267ab9abc3a
  have hBridge3 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge10 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56981024381014141723324895995664846447700625 : Int) * (7548577639596359197225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (430125686523818324312386980734370713867312825749028012672130765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P07AtanP2 * (q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (430125686523818324312386980734370713867312825749028012672130765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (430125686523818324312386980734370713867312825749028012672130765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (430125686523818324312386980734370713867312825749028012672130765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P07AtanP2 * (q11EdgeS001G017082P07AtanDown ^ 2)) = q11EdgeS001G017082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07AtanDown ^ 2) 2 q11EdgeS001G017082P07AtanP2 q11EdgeS001G017082P07AtanP3 q11EdgeS001G017082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a3326ce9bde09ca : q11EdgeS001G017082P07AtanP4 = N3.frac (3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanP4_exact : (q11EdgeS001G017082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P07AtanP4 = N3.frac (3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a3326ce9bde09ca
  have hBridge2 : q11EdgeS001G017082P07AtanP3 = N3.frac (430125686523818324312386980734370713867312825749028012672130765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7647e9b5872f9f3
  have hBridge3 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge10 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (430125686523818324312386980734370713867312825749028012672130765625 : Int) * (7548577639596359197225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P07AtanP3 * (q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P07AtanP3 * (q11EdgeS001G017082P07AtanDown ^ 2)) = q11EdgeS001G017082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07AtanDown ^ 2) 3 q11EdgeS001G017082P07AtanP3 q11EdgeS001G017082P07AtanP4 q11EdgeS001G017082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe0bec4b6a7e0111 : q11EdgeS001G017082P07AtanP5 = N3.frac (24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanP5_exact : (q11EdgeS001G017082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P07AtanP5 = N3.frac (24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe0bec4b6a7e0111
  have hBridge2 : q11EdgeS001G017082P07AtanP4 = N3.frac (3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a3326ce9bde09ca
  have hBridge3 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge10 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3246837139509728052924130710214874369389555669354477134373091590842013889893349625390625 : Int) * (7548577639596359197225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P07AtanP4 * (q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P07AtanP4 * (q11EdgeS001G017082P07AtanDown ^ 2)) = q11EdgeS001G017082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07AtanDown ^ 2) 4 q11EdgeS001G017082P07AtanP4 q11EdgeS001G017082P07AtanP5 q11EdgeS001G017082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d5515722b841160a : q11EdgeS001G017082P07AtanP6 = N3.frac (185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanP6_exact : (q11EdgeS001G017082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P07AtanP6 = N3.frac (185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d5515722b841160a
  have hBridge2 : q11EdgeS001G017082P07AtanP5 = N3.frac (24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe0bec4b6a7e0111
  have hBridge3 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86882550835 : Int) * (86882550835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7548577639596359197225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P07AtanDown ^ 2) = (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanDown) := pow_two q11EdgeS001G017082P07AtanDown
  have hBridge10 : (q11EdgeS001G017082P07AtanDown ^ 2) = N3.frac (7548577639596359197225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24509002230714137793312438394361086454142937592018267193341200983743318585732288642211796038698582602041015625 : Int) * (7548577639596359197225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P07AtanP5 * (q11EdgeS001G017082P07AtanDown ^ 2)) = N3.frac (185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P07AtanP5 * (q11EdgeS001G017082P07AtanDown ^ 2)) = q11EdgeS001G017082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P07AtanDown ^ 2) 5 q11EdgeS001G017082P07AtanP5 q11EdgeS001G017082P07AtanP6 q11EdgeS001G017082P07AtanP5_exact hBridge19
def q11EdgeS001G017082P07AtanSeries : QI := ⟨((2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Rat) / (9009 * 2 ^ 520)), ((2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G017082P07AtanShifted : QI := ⟨((2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Rat) / (9009 * 2 ^ 520)), ((2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G017082P07AtanPositive : QI := ⟨((4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G017082P07AtanValue : QI := ⟨((1640406433497 : Rat) / 1099511627776), ((1640406433499 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b80bab8433339e15 : q11EdgeS001G017082P07AtanSeries.lo = N3.frac (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d38c243b95eecee : q11EdgeS001G017082P07AtanSeries.hi = N3.frac (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanSeries_exact : atser q11EdgeS001G017082P07AtanRatio = q11EdgeS001G017082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P07AtanRatio q11EdgeS001G017082P07AtanDown q11EdgeS001G017082P07AtanUp q11EdgeS001G017082P07AtanH0 q11EdgeS001G017082P07AtanP6 q11EdgeS001G017082P07AtanSeries
    q11EdgeS001G017082P07AtanDown_exact q11EdgeS001G017082P07AtanUp_exact q11EdgeS001G017082P07AtanH0_exact q11EdgeS001G017082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P07AtanDown = N3.frac (86882550835) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P07AtanUp = N3.frac (21720637709) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G017082P07AtanH0 = N3.frac (1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_17c8e502b64f1218
  have hBridge7 : q11EdgeS001G017082P07AtanP6 = N3.frac (185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d5515722b841160a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86882550835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86882550835 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (86882550835 : Int) * (1785788491000072893794584381860826321802363955384155407386271986874188619297827626709999722395348623355525038560452443171593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (155153859349871773183813533604720294799099955176835554135777910380733145465521970782698954683849764736233672440843844614455877450430155 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanH0) = N3.frac (155153859349871773183813533604720294799099955176835554135777910380733145465521970782698954683849764736233672440843844614455877450430155) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86882550835 : Int) * (185008106207586028442857493657116999633957623101453100652961967834246129676094404232138365073180311224824968062023141099648681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16073976192467672178822322085325157780239999581347769379849339863680524215485274159957800644224376885111976401625976989536604383282332763671875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanP6) = N3.frac (16073976192467672178822322085325157780239999581347769379849339863680524215485274159957800644224376885111976401625976989536604383282332763671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16073976192467672178822322085325157780239999581347769379849339863680524215485274159957800644224376885111976401625976989536604383282332763671875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16073976192467672178822322085325157780239999581347769379849339863680524215485274159957800644224376885111976401625976989536604383282332763671875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanP6) / (13 : Rat)) = N3.frac (16073976192467672178822322085325157780239999581347769379849339863680524215485274159957800644224376885111976401625976989536604383282332763671875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((155153859349871773183813533604720294799099955176835554135777910380733145465521970782698954683849764736233672440843844614455877450430155 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16073976192467672178822322085325157780239999581347769379849339863680524215485274159957800644224376885111976401625976989536604383282332763671875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanH0) - ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanP6) / (13 : Rat))) = N3.frac (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((155153859349871773183813533604720294799099955176835554135777910380733145465521970782698954683849764736233672440843844614455877450430155 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16073976192467672178822322085325157780239999581347769379849339863680524215485274159957800644224376885111976401625976989536604383282332763671875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2438403585551927322322380915225426735577670111012896847594314508373365999090966057473833507448690226759794373910927721854764425645062734336967275404705381394015 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanH0) + ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanP6) / (13 : Rat))) = N3.frac (2438403585551927322322380915225426735577670111012896847594314508373365999090966057473833507448690226759794373910927721854764425645062734336967275404705381394015) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21720637709 : Int) * 1099511627776 - (86882550835 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G017082P07AtanUp - q11EdgeS001G017082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2438403585551927322322380915225426735577670111012896847594314508373365999090966057473833507448690226759794373910927721854764425645062734336967275404705381394015 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanH0) + ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P07AtanUp - q11EdgeS001G017082P07AtanDown)) = N3.frac (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P07AtanSeries.lo = N3.frac (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b80bab8433339e15
  have hBridge52 : q11EdgeS001G017082P07AtanSeries.hi = N3.frac (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d38c243b95eecee
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanH0) - ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanP6) / (13 : Rat))) = q11EdgeS001G017082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanH0) + ((q11EdgeS001G017082P07AtanDown * q11EdgeS001G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P07AtanUp - q11EdgeS001G017082P07AtanDown)) = q11EdgeS001G017082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b2672ad1cc61d90b : q11EdgeS001G017082P07AtanShifted.lo = N3.frac (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2aec34254bfaddc : q11EdgeS001G017082P07AtanShifted.hi = N3.frac (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanShifted_exact : atanS q11EdgeS001G017082P07AtanReduced = q11EdgeS001G017082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P07AtanReduced q11EdgeS001G017082P07AtanRatio q11EdgeS001G017082P07AtanIndex q11EdgeS001G017082P07AtanSeries q11EdgeS001G017082P07AtanShifted
    q11EdgeS001G017082P07AtanIndex_exact q11EdgeS001G017082P07AtanRatio_exact q11EdgeS001G017082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P07AtanSeries.lo = N3.frac (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b80bab8433339e15
  have hBridge5 : q11EdgeS001G017082P07AtanSeries.hi = N3.frac (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d38c243b95eecee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P07AtanSeries.lo) = N3.frac (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P07AtanSeries.hi) = N3.frac (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P07AtanShifted.lo = N3.frac (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2672ad1cc61d90b
  have hBridge17 : q11EdgeS001G017082P07AtanShifted.hi = N3.frac (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2aec34254bfaddc
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P07AtanSeries.lo) = q11EdgeS001G017082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P07AtanSeries.hi) = q11EdgeS001G017082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_567e8b433866ce8f : q11EdgeS001G017082P07AtanPositive.lo = N3.frac (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_112147c4b9a6464c : q11EdgeS001G017082P07AtanPositive.hi = N3.frac (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P07AtanPositive_exact : atanP q11EdgeS001G017082P07AtanMagnitude = q11EdgeS001G017082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P07AtanMagnitude q11EdgeS001G017082P07AtanReduced q11EdgeS001G017082P07AtanShifted q11EdgeS001G017082P07AtanPositive
    q11EdgeS001G017082P07AtanReduced_exact q11EdgeS001G017082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P07AtanMagnitude = N3.frac (199830709329389658083) (15790466715625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15790466715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15790466715624999999 rfl
  have hInt7 : (1 : Int) * 15790466715625000000 < (199830709329389658083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184040242613764658082 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P07AtanShifted.lo = N3.frac (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2672ad1cc61d90b
  have hBridge24 : q11EdgeS001G017082P07AtanShifted.hi = N3.frac (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2aec34254bfaddc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2438403585580051155012177689237943545020876746261385968261583233471456144140231031468860775920354064442293373079106602677237177910727825149861983567029749589599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P07AtanShifted.hi) = N3.frac (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2438403585551905043791378155031786887839259850344213434954894760365005527905914996267270844858704525248101478924564956655471772040955236603292046091494932175265 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P07AtanShifted.lo) = N3.frac (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P07AtanPositive.lo = N3.frac (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_567e8b433866ce8f
  have hBridge46 : q11EdgeS001G017082P07AtanPositive.hi = N3.frac (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_112147c4b9a6464c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P07AtanShifted.hi) = q11EdgeS001G017082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P07AtanShifted.lo) = q11EdgeS001G017082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P07AtanValue_exact : atanI q11EdgeS001G017082P07AtanArgument = q11EdgeS001G017082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P07AtanArgument q11EdgeS001G017082P07AtanMagnitude q11EdgeS001G017082P07AtanPositive q11EdgeS001G017082P07AtanValue
    q11EdgeS001G017082P07AtanMagnitude_exact q11EdgeS001G017082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P07AtanArgument = N3.frac (199830709329389658083) (15790466715625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15790466715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15790466715624999999 rfl
  have hInt7 : (0 : Int) * 15790466715625000000 ≤ (199830709329389658083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199830709329389658083 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P07AtanPositive.lo = N3.frac (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_567e8b433866ce8f
  have hBridge10 : q11EdgeS001G017082P07AtanPositive.hi = N3.frac (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_112147c4b9a6464c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1640406433497 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 888196622261944229305060587816075577694042374034835060189709046895463297302389195199009496331066897219500888824581740230240166652383453371144881942108452800112748749737951232 rfl
  have hInt13 : (4399730308432038965480279294455264335606155122598798911711301350448100687598469200964220276309047707987088575927347470280777343916805291957601214031740812087135189665423343057 : Int) * 1099511627776 < ((1640406433497 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2060800976391689981389822010055908498537930445245362008655788146622343639878582111295328529845340157957732924905937127741963659769804697230598788563160385599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P07AtanPositive.lo) = N3.frac (1640406433497) 1099511627776 := root129_rdn_cert (1640406433497 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1640406433499 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 890532711766705006601532771127259893083784409836895764463954769270956234339672149702467880645250818985514269811386088347258418677000486161620140301419538105878453218101428223 rfl
  have hInt17 : (4399730308434723187832823310292594993039407147884947289324620683491573760825150227276199219886787733281213393171051241513023891810623881756691696500370499923267496579961405999 : Int) * 1099511627776 ≤ (1640406433499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2058464886886929204093349826744724183148188409443301304381542424246850702841299156791870145531156236191719543919132779624945407745187664440123530203849300294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G017082P07AtanPositive.hi) = N3.frac (1640406433499) 1099511627776 := root129_rup_cert (1640406433499 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P07AtanValue.lo = N3.frac (1640406433497) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082P07AtanValue.hi = N3.frac (1640406433499) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640406433497 : Int) * 1099511627776 = (1640406433497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P07AtanPositive.lo) = q11EdgeS001G017082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640406433499 : Int) * 1099511627776 = (1640406433499 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P07AtanPositive.hi) = q11EdgeS001G017082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P07 : EV := ⟨⟨((-891089975151 : Rat) / 1099511627776), ((-891089975147 : Rat) / 1099511627776)⟩, ⟨((543554492411 : Rat) / 2199023255552), ((271777246207 : Rat) / 1099511627776)⟩, ⟨((1640406433497 : Rat) / 1099511627776), ((1640406433499 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082P07AtU_exact : edge q11EdgeS001G017082P07U q11EdgeS001G017082Y = q11EdgeS001G017082P07 := by
  refine q11Edge082_exact q11EdgeS001G017082P07U q11EdgeS001G017082Y q11EdgeS001G017082P07LogArgument q11EdgeS001G017082P07AtanArgument q11EdgeS001G017082P07LogValue q11EdgeS001G017082P07AtanValue q11EdgeS001G017082P07
    q11EdgeS001G017082P07LogArgument_exact q11EdgeS001G017082P07AtanArgument_exact q11EdgeS001G017082P07LogValue_exact q11EdgeS001G017082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P07U = N3.frac (199830709329389658083) (156554297891005600625) := rfl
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
  have hInt17 : 0 < (156554297891005600625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156554297891005600624 rfl
  have hInt18 : (0 : Int) * 156554297891005600625 ≤ (199830709329389658083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199830709329389658083 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P07LogValue.lo = N3.frac (543554492411) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082P07LogValue.hi = N3.frac (271777246207) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543554492411 : Int) * (2199023255552 : Int) = (543554492411 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.lo) = N3.frac (543554492411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271777246207 : Int) * (1099511627776 : Int) = (271777246207 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.hi) = N3.frac (271777246207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P07AtanValue.lo = N3.frac (1640406433497) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082P07AtanValue.hi = N3.frac (1640406433499) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543554492411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655468763141 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1655468763141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156554297891005600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344266541818936743545452625920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199830709329389658083 : Int) * (-1655468763141 : Int) * (344266541818936743545452625920000 : Int) = (-330813497211113386827100903118703 : Int) * 156554297891005600625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330813497211113386827100903118703) (344266541818936743545452625920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (331025520979746868793704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1640406433497 : Int) * (331025520979746868793704448 : Int) = (49813044592752872256328125 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P07AtanValue.lo) = N3.frac (49813044592752872256328125) (331025520979746868793704448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344266541818936743545452625920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (331025520979746868793704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344266541818936743545452625920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330813497211113386827100903118703 : Int) * 331025520979746868793704448 + (49813044592752872256328125 : Int) * 344266541818936743545452625920000) * (344266541818936743545452625920000 : Int) = (-279007930834650399680519653118703 : Int) * 344266541818936743545452625920000 * 331025520979746868793704448 := rfl
  have hBridge57 : ((q11EdgeS001G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P07AtanValue.lo)) = N3.frac (-279007930834650399680519653118703) (344266541818936743545452625920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271777246207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827734381569 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827734381569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156554297891005600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172133270909468371772726312960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199830709329389658083 : Int) * (-827734381569 : Int) * (172133270909468371772726312960000 : Int) = (-165406748605256947349556367072227 : Int) * 156554297891005600625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.hi) - (1 : Rat))) = N3.frac (-165406748605256947349556367072227) (172133270909468371772726312960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1640406433499 : Int) * (4303331772736709294318157824 : Int) = (647569579706576862668046875 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P07AtanValue.hi) = N3.frac (647569579706576862668046875) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172133270909468371772726312960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172133270909468371772726312960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-165406748605256947349556367072227 : Int) * 4303331772736709294318157824 + (647569579706576862668046875 : Int) * 172133270909468371772726312960000) * (172133270909468371772726312960000 : Int) = (-139503965416993872842834492072227 : Int) * 172133270909468371772726312960000 * 4303331772736709294318157824 := rfl
  have hBridge77 : ((q11EdgeS001G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P07AtanValue.hi)) = N3.frac (-139503965416993872842834492072227) (172133270909468371772726312960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344266541818936743545452625920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-891089975151 : Int) * 344266541818936743545452625920000 ≤ (-279007930834650399680519653118703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336961890541085911996488034025472 rfl
  have hInt80 : (-279007930834650399680519653118703 : Int) * 1099511627776 < ((-891089975151 : Int)+1) * 344266541818936743545452625920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7304651277850831548964591894527 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P07AtanValue.lo))) = N3.frac (-891089975151) 1099511627776 := root129_rdn_cert (-891089975151 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172133270909468371772726312960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-891089975147 : Int)-1) * 172133270909468371772726312960000 < (-139503965416993872842834492072227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16379018807401923639594186702847 rfl
  have hInt84 : (-139503965416993872842834492072227 : Int) * 1099511627776 ≤ (-891089975147 : Int) * 172133270909468371772726312960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155754252102066448133132126257152 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P07AtanValue.hi))) = N3.frac (-891089975147) 1099511627776 := root129_rup_cert (-891089975147 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P07.g.lo = N3.frac (-891089975151) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-891089975151 : Int) * 1099511627776 = (-891089975151 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P07AtanValue.lo))) = q11EdgeS001G017082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P07.g.hi = N3.frac (-891089975147) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-891089975147 : Int) * 1099511627776 = (-891089975147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P07AtanValue.hi))) = q11EdgeS001G017082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P07.l.lo = N3.frac (543554492411) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543554492411 : Int) * 2199023255552 = (543554492411 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.lo) = q11EdgeS001G017082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P07.l.hi = N3.frac (271777246207) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271777246207 : Int) * 1099511627776 = (271777246207 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P07LogValue.hi) = q11EdgeS001G017082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P07.a.lo = N3.frac (1640406433497) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1640406433497 : Int) * 1099511627776 = (1640406433497 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082P07AtanValue.lo = q11EdgeS001G017082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P07.a.hi = N3.frac (1640406433499) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1640406433499 : Int) * 1099511627776 = (1640406433499 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082P07AtanValue.hi = q11EdgeS001G017082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P07_exact : edge (q11EdgeS001G017082X - pinnedEdge 7) q11EdgeS001G017082Y = q11EdgeS001G017082P07 := by
  rw [q11EdgeS001G017082P07U_exact]
  exact q11EdgeS001G017082P07AtU_exact

end Li2Lean.P0.Q11Data
end
