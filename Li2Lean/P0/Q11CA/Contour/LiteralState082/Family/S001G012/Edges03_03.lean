/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G012.Coordinates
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
def q11EdgeS001G012082P03U : Rat := ((2225177133512279682399 : Rat) / 1252028981537306911250)
def q11EdgeS001G012082P03LogArgument : Rat := ((4964713503105664725819601487132820310395201 : Rat) / 1567576570609346010441888589377015376562500)
def q11EdgeS001G012082P03AtanArgument : Rat := ((741725711170759894133 : Rat) / 38442204237500000000)
theorem q11EdgeS001G012082P03U_exact : q11EdgeS001G012082X - pinnedEdge 3 = q11EdgeS001G012082P03U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252028981537306911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (20 : Int) * 5008115926149227645000) * (1252028981537306911250 : Int) = (2225177133512279682399 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 3) = N3.frac (2225177133512279682399) (1252028981537306911250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P03U = N3.frac (2225177133512279682399) (1252028981537306911250) := rfl
  have hInt9 : (1252028981537306911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252028981537306911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2225177133512279682399 : Int) * 1252028981537306911250 = (2225177133512279682399 : Int) * 1252028981537306911250 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 3) = q11EdgeS001G012082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P03LogArgument_exact : q11EdgeS001G012082P03U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P03LogArgument := by
  have hBridge1 : q11EdgeS001G012082P03U = N3.frac (2225177133512279682399) (1252028981537306911250) := rfl
  have hInt2 : (1252028981537306911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252028981537306911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567576570609346010441888589377015376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225177133512279682399 : Int) * (2225177133512279682399 : Int) * (1567576570609346010441888589377015376562500 : Int) = (4951413275505925759211945237132820310395201 : Int) * 1252028981537306911250 * 1252028981537306911250 := rfl
  have hBridge6 : (q11EdgeS001G012082P03U * q11EdgeS001G012082P03U) = N3.frac (4951413275505925759211945237132820310395201) (1567576570609346010441888589377015376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03U ^ 2) = (q11EdgeS001G012082P03U * q11EdgeS001G012082P03U) := pow_two q11EdgeS001G012082P03U
  have hBridge8 : (q11EdgeS001G012082P03U ^ 2) = N3.frac (4951413275505925759211945237132820310395201) (1567576570609346010441888589377015376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt10 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92261290170000000 : Int) * (92261290170000000 : Int) * (1003249005189981446682808697201289841 : Int) = (8512145663832938628900000000000000 : Int) * 1001623185229845529 * 1001623185229845529 := rfl
  have hBridge14 : (q11EdgeS001G012082Y * q11EdgeS001G012082Y) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G012082Y ^ 2) = (q11EdgeS001G012082Y * q11EdgeS001G012082Y) := pow_two q11EdgeS001G012082Y
  have hBridge16 : (q11EdgeS001G012082Y ^ 2) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := hBridge15.trans hBridge14
  have hInt17 : (1567576570609346010441888589377015376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1567576570609346010441888589377015376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4951413275505925759211945237132820310395201 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 1567576570609346010441888589377015376562500) * (1567576570609346010441888589377015376562500 : Int) = (4964713503105664725819601487132820310395201 : Int) * 1567576570609346010441888589377015376562500 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P03U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (4964713503105664725819601487132820310395201) (1567576570609346010441888589377015376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P03LogArgument = N3.frac (4964713503105664725819601487132820310395201) (1567576570609346010441888589377015376562500) := rfl
  have hInt23 : (1567576570609346010441888589377015376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1567576570609346010441888589377015376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4964713503105664725819601487132820310395201 : Int) * 1567576570609346010441888589377015376562500 = (4964713503105664725819601487132820310395201 : Int) * 1567576570609346010441888589377015376562500 := rfl
  have hBridge26 : ((q11EdgeS001G012082P03U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P03AtanArgument_exact : q11EdgeS001G012082P03U / q11EdgeS001G012082Y = q11EdgeS001G012082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P03U = N3.frac (2225177133512279682399) (1252028981537306911250) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (1252028981537306911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38442204237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2225177133512279682399 : Int) * 1001623185229845529 * (38442204237500000000 : Int) = (741725711170759894133 : Int) * 1252028981537306911250 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P03U / q11EdgeS001G012082Y) = N3.frac (741725711170759894133) (38442204237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P03AtanArgument = N3.frac (741725711170759894133) (38442204237500000000) := rfl
  have hInt10 : (38442204237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38442204237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (741725711170759894133 : Int) * 38442204237500000000 = (741725711170759894133 : Int) * 38442204237500000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P03U / q11EdgeS001G012082Y) = q11EdgeS001G012082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P03LogK : Int := 2
def q11EdgeS001G012082P03LogDown : Rat := ((435286569695 : Rat) / 549755813888)
def q11EdgeS001G012082P03LogUp : Rat := ((870573139391 : Rat) / 1099511627776)
def q11EdgeS001G012082P03LogY : Rat := ((-114469244193 : Rat) / 985042383583)
theorem q11EdgeS001G012082P03LogK_exact : logRed q11EdgeS001G012082P03LogArgument = q11EdgeS001G012082P03LogK := by
  have hBridge1 : q11EdgeS001G012082P03LogArgument = N3.frac (4964713503105664725819601487132820310395201) (1567576570609346010441888589377015376562500) := rfl
  have hInt2 : (1567576570609346010441888589377015376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (171985875678001662116081213179662122457301 : Int) * 4964713503105664725819601487132820310395201 + (-544701047037284795897927383059000275380277 : Int) * 1567576570609346010441888589377015376562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P03LogArgument.num = (4964713503105664725819601487132820310395201 : Int) ∧ q11EdgeS001G012082P03LogArgument.den = (1567576570609346010441888589377015376562500 : Nat) := N3.canonical hInt2 (171985875678001662116081213179662122457301) (-544701047037284795897927383059000275380277) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4964713503105664725819601487132820310395201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4964713503105664725819601487132820310395201 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4964713503105664725819601487132820310395201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1567576570609346010441888589377015376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1567576570609346010441888589377015376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1567576570609346010441888589377015376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1567576570609346010441888589377015376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3135153141218692020883777178754030753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4964713503105664725819601487132820310395201 : Int) * 1 * (3135153141218692020883777178754030753125000 : Int) = (4964713503105664725819601487132820310395201 : Int) * 1567576570609346010441888589377015376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P03LogArgument / pow2z (1 : Int)) = N3.frac (4964713503105664725819601487132820310395201) (3135153141218692020883777178754030753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3135153141218692020883777178754030753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3135153141218692020883777178754030753124999 rfl
  have hInt41 : (4 : Int) * 3135153141218692020883777178754030753125000 < (4964713503105664725819601487132820310395201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2353527944442226093923695746382337918685602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G012082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4964713503105664725819601487132820310395201 : Int) - (Nat.log2 1567576570609346010441888589377015376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G012082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G012082P03LogDown_exact : rdn (q11EdgeS001G012082P03LogArgument / pow2z q11EdgeS001G012082P03LogK) = q11EdgeS001G012082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogArgument = N3.frac (4964713503105664725819601487132820310395201) (1567576570609346010441888589377015376562500) := rfl
  have hInt10 : (1567576570609346010441888589377015376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4964713503105664725819601487132820310395201 : Int) * 1 * (6270306282437384041767554357508061506250000 : Int) = (4964713503105664725819601487132820310395201 : Int) * 1567576570609346010441888589377015376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P03LogArgument / pow2z q11EdgeS001G012082P03LogK) = N3.frac (4964713503105664725819601487132820310395201) (6270306282437384041767554357508061506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6270306282437384041767554357508061506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870573139390 : Int) * 6270306282437384041767554357508061506250000 ≤ (4964713503105664725819601487132820310395201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2843207671748085186770055867066419181202976 rfl
  have hInt18 : (4964713503105664725819601487132820310395201 : Int) * 1099511627776 < ((870573139390 : Int)+1) * 6270306282437384041767554357508061506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3427098610689298854997498490441642325047023 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P03LogArgument / pow2z q11EdgeS001G012082P03LogK)) = N3.frac (870573139390) 1099511627776 := root129_rdn_cert (870573139390 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P03LogDown = N3.frac (435286569695) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870573139390 : Int) * 549755813888 = (435286569695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P03LogArgument / pow2z q11EdgeS001G012082P03LogK)) = q11EdgeS001G012082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P03LogUp_exact : rup (q11EdgeS001G012082P03LogArgument / pow2z q11EdgeS001G012082P03LogK) = q11EdgeS001G012082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogArgument = N3.frac (4964713503105664725819601487132820310395201) (1567576570609346010441888589377015376562500) := rfl
  have hInt10 : (1567576570609346010441888589377015376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4964713503105664725819601487132820310395201 : Int) * 1 * (6270306282437384041767554357508061506250000 : Int) = (4964713503105664725819601487132820310395201 : Int) * 1567576570609346010441888589377015376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P03LogArgument / pow2z q11EdgeS001G012082P03LogK) = N3.frac (4964713503105664725819601487132820310395201) (6270306282437384041767554357508061506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6270306282437384041767554357508061506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870573139391 : Int)-1) * 6270306282437384041767554357508061506250000 < (4964713503105664725819601487132820310395201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2843207671748085186770055867066419181202975 rfl
  have hInt18 : (4964713503105664725819601487132820310395201 : Int) * 1099511627776 ≤ (870573139391 : Int) * 6270306282437384041767554357508061506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3427098610689298854997498490441642325047024 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P03LogArgument / pow2z q11EdgeS001G012082P03LogK)) = N3.frac (870573139391) 1099511627776 := root129_rup_cert (870573139391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P03LogUp = N3.frac (870573139391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870573139391 : Int) * 1099511627776 = (870573139391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P03LogArgument / pow2z q11EdgeS001G012082P03LogK)) = q11EdgeS001G012082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P03LogY_exact : logCoordinate q11EdgeS001G012082P03LogDown = q11EdgeS001G012082P03LogY := by
  have hBridge1 : q11EdgeS001G012082P03LogDown = N3.frac (435286569695) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435286569695 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114469244193 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P03LogDown - (1 : Rat)) = N3.frac (-114469244193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435286569695 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985042383583 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P03LogDown + (1 : Rat)) = N3.frac (985042383583) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114469244193 : Int) * 549755813888 * (985042383583 : Int) = (-114469244193 : Int) * 549755813888 * (985042383583 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P03LogDown - (1 : Rat)) / (q11EdgeS001G012082P03LogDown + (1 : Rat))) = N3.frac (-114469244193) (985042383583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P03LogDown = ((q11EdgeS001G012082P03LogDown - (1 : Rat)) / (q11EdgeS001G012082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P03LogDown = N3.frac (-114469244193) (985042383583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt23 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114469244193 : Int) * 985042383583 = (-114469244193 : Int) * 985042383583 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P03LogDown = q11EdgeS001G012082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P03LogH0 : Rat := ((332641451428387677931595692844453004536729664227485729743607965407932197755153488215328333174991527081018253465341996066828 : Rat) / 331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865)
def q11EdgeS001G012082P03LogH1 : Rat := ((344063645096020307740580285724982044551134080777589036894762018776000427885268339643456827212179361 : Rat) / 1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355)
def q11EdgeS001G012082P03LogH2 : Rat := ((71028614795566777833385166289411089971426659451139860884202131943319923808 : Rat) / 351714468005640037961070455073217126472501628374085911077774536873671552065)
def q11EdgeS001G012082P03LogH3 : Rat := ((10466462891304100028521176570768194637104970086071 : Rat) / 72495390677952026063582029116284099694316998656717)
def q11EdgeS001G012082P03LogH4 : Rat := ((10791322342798709165088020 : Rat) / 96060541248032932683871011)
def q11EdgeS001G012082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P03LogP1 : Rat := ((13103207866116664221249 : Rat) / 970308497454878107917889)
def q11EdgeS001G012082P03LogP2 : Rat := ((171694056382661625039114932829787635623120001 : Rat) / 941498580233143195630935443068624671354766216321)
def q11EdgeS001G012082P03LogP3 : Rat := ((2249742910158769864609838461964400169009201926945148131776341101249 : Rat) / 913544072741922176522260922268096432396108125646976392409803991879666369)
def q11EdgeS001G012082P03LogP4 : Rat := ((29478848997132589103463522213003786075921868768008884877549003166917633290253805646240001 : Rat) / 886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041)
def q11EdgeS001G012082P03LogP5 : Rat := ((386267486063293079947016450247251612105459403846029763894977076695766190681261807727780812244325054901617981249 : Rat) / 860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449)
def q11EdgeS001G012082P03LogP6 : Rat := ((5061343161809650854480495862007654340970524444847811097749867287154931676306983726555249775298956691891211454478653736726510069360001 : Rat) / 834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161)
theorem q11EdgeS001G012082P03LogH6_exact : hsum (q11EdgeS001G012082P03LogY ^ 2) 6 0 = q11EdgeS001G012082P03LogH6 := by
  have hBridge1 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt2 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge6 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge8 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P03LogH5_exact : hsum (q11EdgeS001G012082P03LogY ^ 2) 5 1 = q11EdgeS001G012082P03LogH5 := by
  have hBridge1 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt2 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge6 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge8 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13103207866116664221249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970308497454878107917889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH6)) = q11EdgeS001G012082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 5 0 q11EdgeS001G012082P03LogH6 q11EdgeS001G012082P03LogH5 q11EdgeS001G012082P03LogH6_exact hBridge32
theorem q11EdgeS001G012082P03LogH4_exact : hsum (q11EdgeS001G012082P03LogY ^ 2) 4 2 = q11EdgeS001G012082P03LogH4 := by
  have hBridge1 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt2 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge6 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge8 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogH4 = N3.frac (10791322342798709165088020) (96060541248032932683871011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10673393472003659187096779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13103207866116664221249 : Int) * (1 : Int) * (10673393472003659187096779 : Int) = (13103207866116664221249 : Int) * 970308497454878107917889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH5) = N3.frac (13103207866116664221249) (10673393472003659187096779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10673393472003659187096779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96060541248032932683871011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10673393472003659187096779 + (13103207866116664221249 : Int) * 9) * (96060541248032932683871011 : Int) = (10791322342798709165088020 : Int) * 9 * 10673393472003659187096779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH5)) = N3.frac (10791322342798709165088020) (96060541248032932683871011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96060541248032932683871011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96060541248032932683871011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10791322342798709165088020 : Int) * 96060541248032932683871011 = (10791322342798709165088020 : Int) * 96060541248032932683871011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH5)) = q11EdgeS001G012082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 4 1 q11EdgeS001G012082P03LogH5 q11EdgeS001G012082P03LogH4 q11EdgeS001G012082P03LogH5_exact hBridge32
theorem q11EdgeS001G012082P03LogH3_exact : hsum (q11EdgeS001G012082P03LogY ^ 2) 3 3 = q11EdgeS001G012082P03LogH3 := by
  have hBridge1 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt2 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge6 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge8 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogH3 = N3.frac (10466462891304100028521176570768194637104970086071) (72495390677952026063582029116284099694316998656717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P03LogH4 = N3.frac (10791322342798709165088020) (96060541248032932683871011) := rfl
  have hInt19 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96060541248032932683871011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10356484382564575151940289873754871384902428379531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13103207866116664221249 : Int) * (10791322342798709165088020 : Int) * (10356484382564575151940289873754871384902428379531 : Int) = (15711215534217839511555242430474750314648815220 : Int) * 970308497454878107917889 * 96060541248032932683871011 := rfl
  have hBridge23 : ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH4) = N3.frac (15711215534217839511555242430474750314648815220) (10356484382564575151940289873754871384902428379531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10356484382564575151940289873754871384902428379531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72495390677952026063582029116284099694316998656717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10356484382564575151940289873754871384902428379531 + (15711215534217839511555242430474750314648815220 : Int) * 7) * (72495390677952026063582029116284099694316998656717 : Int) = (10466462891304100028521176570768194637104970086071 : Int) * 7 * 10356484382564575151940289873754871384902428379531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH4)) = N3.frac (10466462891304100028521176570768194637104970086071) (72495390677952026063582029116284099694316998656717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72495390677952026063582029116284099694316998656717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72495390677952026063582029116284099694316998656717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10466462891304100028521176570768194637104970086071 : Int) * 72495390677952026063582029116284099694316998656717 = (10466462891304100028521176570768194637104970086071 : Int) * 72495390677952026063582029116284099694316998656717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH4)) = q11EdgeS001G012082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 3 2 q11EdgeS001G012082P03LogH4 q11EdgeS001G012082P03LogH3 q11EdgeS001G012082P03LogH4_exact hBridge32
theorem q11EdgeS001G012082P03LogH2_exact : hsum (q11EdgeS001G012082P03LogY ^ 2) 2 4 = q11EdgeS001G012082P03LogH2 := by
  have hBridge1 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt2 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge6 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge8 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogH2 = N3.frac (71028614795566777833385166289411089971426659451139860884202131943319923808) (351714468005640037961070455073217126472501628374085911077774536873671552065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P03LogH3 = N3.frac (10466462891304100028521176570768194637104970086071) (72495390677952026063582029116284099694316998656717) := rfl
  have hInt19 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72495390677952026063582029116284099694316998656717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70342893601128007592214091014643425294500325674817182215554907374734310413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13103207866116664221249 : Int) * (10466462891304100028521176570768194637104970086071 : Int) * (70342893601128007592214091014643425294500325674817182215554907374734310413 : Int) = (137144238887754048234215054953532935385266755264535733729444913717122679 : Int) * 970308497454878107917889 * 72495390677952026063582029116284099694316998656717 := rfl
  have hBridge23 : ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH3) = N3.frac (137144238887754048234215054953532935385266755264535733729444913717122679) (70342893601128007592214091014643425294500325674817182215554907374734310413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70342893601128007592214091014643425294500325674817182215554907374734310413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351714468005640037961070455073217126472501628374085911077774536873671552065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70342893601128007592214091014643425294500325674817182215554907374734310413 + (137144238887754048234215054953532935385266755264535733729444913717122679 : Int) * 5) * (351714468005640037961070455073217126472501628374085911077774536873671552065 : Int) = (71028614795566777833385166289411089971426659451139860884202131943319923808 : Int) * 5 * 70342893601128007592214091014643425294500325674817182215554907374734310413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH3)) = N3.frac (71028614795566777833385166289411089971426659451139860884202131943319923808) (351714468005640037961070455073217126472501628374085911077774536873671552065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351714468005640037961070455073217126472501628374085911077774536873671552065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351714468005640037961070455073217126472501628374085911077774536873671552065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71028614795566777833385166289411089971426659451139860884202131943319923808 : Int) * 351714468005640037961070455073217126472501628374085911077774536873671552065 = (71028614795566777833385166289411089971426659451139860884202131943319923808 : Int) * 351714468005640037961070455073217126472501628374085911077774536873671552065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH3)) = q11EdgeS001G012082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 2 3 q11EdgeS001G012082P03LogH3 q11EdgeS001G012082P03LogH2 q11EdgeS001G012082P03LogH3_exact hBridge32
theorem q11EdgeS001G012082P03LogH1_exact : hsum (q11EdgeS001G012082P03LogY ^ 2) 1 5 = q11EdgeS001G012082P03LogH1 := by
  have hBridge1 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt2 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge6 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge8 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogH1 = N3.frac (344063645096020307740580285724982044551134080777589036894762018776000427885268339643456827212179361) (1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P03LogH2 = N3.frac (71028614795566777833385166289411089971426659451139860884202131943319923808) (351714468005640037961070455073217126472501628374085911077774536873671552065) := rfl
  have hInt19 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351714468005640037961070455073217126472501628374085911077774536873671552065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341271536983694384490781664887568132043574518684203177396690795231853076495012201924516648208390785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13103207866116664221249 : Int) * (71028614795566777833385166289411089971426659451139860884202131943319923808 : Int) * (341271536983694384490781664887568132043574518684203177396690795231853076495012201924516648208390785 : Int) = (930702704108641083266206945804637502519854031128619832690407848049117130085379239646726334596192 : Int) * 970308497454878107917889 * 351714468005640037961070455073217126472501628374085911077774536873671552065 := rfl
  have hBridge23 : ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH2) = N3.frac (930702704108641083266206945804637502519854031128619832690407848049117130085379239646726334596192) (341271536983694384490781664887568132043574518684203177396690795231853076495012201924516648208390785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341271536983694384490781664887568132043574518684203177396690795231853076495012201924516648208390785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 341271536983694384490781664887568132043574518684203177396690795231853076495012201924516648208390785 + (930702704108641083266206945804637502519854031128619832690407848049117130085379239646726334596192 : Int) * 3) * (1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355 : Int) = (344063645096020307740580285724982044551134080777589036894762018776000427885268339643456827212179361 : Int) * 3 * 341271536983694384490781664887568132043574518684203177396690795231853076495012201924516648208390785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH2)) = N3.frac (344063645096020307740580285724982044551134080777589036894762018776000427885268339643456827212179361) (1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344063645096020307740580285724982044551134080777589036894762018776000427885268339643456827212179361 : Int) * 1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355 = (344063645096020307740580285724982044551134080777589036894762018776000427885268339643456827212179361 : Int) * 1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH2)) = q11EdgeS001G012082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 1 4 q11EdgeS001G012082P03LogH2 q11EdgeS001G012082P03LogH1 q11EdgeS001G012082P03LogH2_exact hBridge32
theorem q11EdgeS001G012082P03LogH0_exact : hsum (q11EdgeS001G012082P03LogY ^ 2) 0 6 = q11EdgeS001G012082P03LogH0 := by
  have hBridge1 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt2 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge6 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge8 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P03LogH0 = N3.frac (332641451428387677931595692844453004536729664227485729743607965407932197755153488215328333174991527081018253465341996066828) (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P03LogH1 = N3.frac (344063645096020307740580285724982044551134080777589036894762018776000427885268339643456827212179361) (1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355) := rfl
  have hInt19 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13103207866116664221249 : Int) * (344063645096020307740580285724982044551134080777589036894762018776000427885268339643456827212179361 : Int) * (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 : Int) = (1502779153622315179632443938115918788206883156025883315349503594661605279591099686542342916173976859707704960946391813963 : Int) * 970308497454878107917889 * 1023814610951083153472344994662704396130723556052609532190072385695559229485036605773549944625172355 := rfl
  have hBridge23 : ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH1) = N3.frac (1502779153622315179632443938115918788206883156025883315349503594661605279591099686542342916173976859707704960946391813963) (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 + (1502779153622315179632443938115918788206883156025883315349503594661605279591099686542342916173976859707704960946391813963 : Int) * 1) * (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 : Int) = (332641451428387677931595692844453004536729664227485729743607965407932197755153488215328333174991527081018253465341996066828 : Int) * 1 * 331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH1)) = N3.frac (332641451428387677931595692844453004536729664227485729743607965407932197755153488215328333174991527081018253465341996066828) (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (332641451428387677931595692844453004536729664227485729743607965407932197755153488215328333174991527081018253465341996066828 : Int) * 331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 = (332641451428387677931595692844453004536729664227485729743607965407932197755153488215328333174991527081018253465341996066828 : Int) * 331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P03LogY ^ 2) * q11EdgeS001G012082P03LogH1)) = q11EdgeS001G012082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 0 5 q11EdgeS001G012082P03LogH1 q11EdgeS001G012082P03LogH0 q11EdgeS001G012082P03LogH1_exact hBridge32
theorem q11EdgeS001G012082P03LogP0_exact : (q11EdgeS001G012082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P03LogP0 := by
  have hBridge1 : q11EdgeS001G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P03LogP1_exact : (q11EdgeS001G012082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P03LogP1 := by
  have hBridge1 : q11EdgeS001G012082P03LogP1 = N3.frac (13103207866116664221249) (970308497454878107917889) := rfl
  have hBridge2 : q11EdgeS001G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt4 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge8 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge10 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13103207866116664221249 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 1 * 970308497454878107917889 := rfl
  have hBridge15 : (q11EdgeS001G012082P03LogP0 * (q11EdgeS001G012082P03LogY ^ 2)) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13103207866116664221249 : Int) * 970308497454878107917889 = (13103207866116664221249 : Int) * 970308497454878107917889 := rfl
  have hBridge19 : (q11EdgeS001G012082P03LogP0 * (q11EdgeS001G012082P03LogY ^ 2)) = q11EdgeS001G012082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 0 q11EdgeS001G012082P03LogP0 q11EdgeS001G012082P03LogP1 q11EdgeS001G012082P03LogP0_exact hBridge19
theorem q11EdgeS001G012082P03LogP2_exact : (q11EdgeS001G012082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P03LogP2 := by
  have hBridge1 : q11EdgeS001G012082P03LogP2 = N3.frac (171694056382661625039114932829787635623120001) (941498580233143195630935443068624671354766216321) := rfl
  have hBridge2 : q11EdgeS001G012082P03LogP1 = N3.frac (13103207866116664221249) (970308497454878107917889) := rfl
  have hBridge3 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt4 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge8 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge10 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge9.trans hBridge8
  have hInt11 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (941498580233143195630935443068624671354766216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13103207866116664221249 : Int) * (13103207866116664221249 : Int) * (941498580233143195630935443068624671354766216321 : Int) = (171694056382661625039114932829787635623120001 : Int) * 970308497454878107917889 * 970308497454878107917889 := rfl
  have hBridge15 : (q11EdgeS001G012082P03LogP1 * (q11EdgeS001G012082P03LogY ^ 2)) = N3.frac (171694056382661625039114932829787635623120001) (941498580233143195630935443068624671354766216321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (941498580233143195630935443068624671354766216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941498580233143195630935443068624671354766216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171694056382661625039114932829787635623120001 : Int) * 941498580233143195630935443068624671354766216321 = (171694056382661625039114932829787635623120001 : Int) * 941498580233143195630935443068624671354766216321 := rfl
  have hBridge19 : (q11EdgeS001G012082P03LogP1 * (q11EdgeS001G012082P03LogY ^ 2)) = q11EdgeS001G012082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 1 q11EdgeS001G012082P03LogP1 q11EdgeS001G012082P03LogP2 q11EdgeS001G012082P03LogP1_exact hBridge19
theorem q11EdgeS001G012082P03LogP3_exact : (q11EdgeS001G012082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P03LogP3 := by
  have hBridge1 : q11EdgeS001G012082P03LogP3 = N3.frac (2249742910158769864609838461964400169009201926945148131776341101249) (913544072741922176522260922268096432396108125646976392409803991879666369) := rfl
  have hBridge2 : q11EdgeS001G012082P03LogP2 = N3.frac (171694056382661625039114932829787635623120001) (941498580233143195630935443068624671354766216321) := rfl
  have hBridge3 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt4 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge8 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge10 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge9.trans hBridge8
  have hInt11 : (941498580233143195630935443068624671354766216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (913544072741922176522260922268096432396108125646976392409803991879666369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171694056382661625039114932829787635623120001 : Int) * (13103207866116664221249 : Int) * (913544072741922176522260922268096432396108125646976392409803991879666369 : Int) = (2249742910158769864609838461964400169009201926945148131776341101249 : Int) * 941498580233143195630935443068624671354766216321 * 970308497454878107917889 := rfl
  have hBridge15 : (q11EdgeS001G012082P03LogP2 * (q11EdgeS001G012082P03LogY ^ 2)) = N3.frac (2249742910158769864609838461964400169009201926945148131776341101249) (913544072741922176522260922268096432396108125646976392409803991879666369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (913544072741922176522260922268096432396108125646976392409803991879666369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (913544072741922176522260922268096432396108125646976392409803991879666369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2249742910158769864609838461964400169009201926945148131776341101249 : Int) * 913544072741922176522260922268096432396108125646976392409803991879666369 = (2249742910158769864609838461964400169009201926945148131776341101249 : Int) * 913544072741922176522260922268096432396108125646976392409803991879666369 := rfl
  have hBridge19 : (q11EdgeS001G012082P03LogP2 * (q11EdgeS001G012082P03LogY ^ 2)) = q11EdgeS001G012082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 2 q11EdgeS001G012082P03LogP2 q11EdgeS001G012082P03LogP3 q11EdgeS001G012082P03LogP2_exact hBridge19
theorem q11EdgeS001G012082P03LogP4_exact : (q11EdgeS001G012082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P03LogP4 := by
  have hBridge1 : q11EdgeS001G012082P03LogP4 = N3.frac (29478848997132589103463522213003786075921868768008884877549003166917633290253805646240001) (886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041) := rfl
  have hBridge2 : q11EdgeS001G012082P03LogP3 = N3.frac (2249742910158769864609838461964400169009201926945148131776341101249) (913544072741922176522260922268096432396108125646976392409803991879666369) := rfl
  have hBridge3 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt4 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge8 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge10 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge9.trans hBridge8
  have hInt11 : (913544072741922176522260922268096432396108125646976392409803991879666369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2249742910158769864609838461964400169009201926945148131776341101249 : Int) * (13103207866116664221249 : Int) * (886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041 : Int) = (29478848997132589103463522213003786075921868768008884877549003166917633290253805646240001 : Int) * 913544072741922176522260922268096432396108125646976392409803991879666369 * 970308497454878107917889 := rfl
  have hBridge15 : (q11EdgeS001G012082P03LogP3 * (q11EdgeS001G012082P03LogY ^ 2)) = N3.frac (29478848997132589103463522213003786075921868768008884877549003166917633290253805646240001) (886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29478848997132589103463522213003786075921868768008884877549003166917633290253805646240001 : Int) * 886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041 = (29478848997132589103463522213003786075921868768008884877549003166917633290253805646240001 : Int) * 886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041 := rfl
  have hBridge19 : (q11EdgeS001G012082P03LogP3 * (q11EdgeS001G012082P03LogY ^ 2)) = q11EdgeS001G012082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 3 q11EdgeS001G012082P03LogP3 q11EdgeS001G012082P03LogP4 q11EdgeS001G012082P03LogP3_exact hBridge19
theorem q11EdgeS001G012082P03LogP5_exact : (q11EdgeS001G012082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P03LogP5 := by
  have hBridge1 : q11EdgeS001G012082P03LogP5 = N3.frac (386267486063293079947016450247251612105459403846029763894977076695766190681261807727780812244325054901617981249) (860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449) := rfl
  have hBridge2 : q11EdgeS001G012082P03LogP4 = N3.frac (29478848997132589103463522213003786075921868768008884877549003166917633290253805646240001) (886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041) := rfl
  have hBridge3 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt4 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge8 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge10 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge9.trans hBridge8
  have hInt11 : (886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29478848997132589103463522213003786075921868768008884877549003166917633290253805646240001 : Int) * (13103207866116664221249 : Int) * (860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449 : Int) = (386267486063293079947016450247251612105459403846029763894977076695766190681261807727780812244325054901617981249 : Int) * 886419576581024375300731597110566576736557191387540720510885182420397601285745979024718566775041 * 970308497454878107917889 := rfl
  have hBridge15 : (q11EdgeS001G012082P03LogP4 * (q11EdgeS001G012082P03LogY ^ 2)) = N3.frac (386267486063293079947016450247251612105459403846029763894977076695766190681261807727780812244325054901617981249) (860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386267486063293079947016450247251612105459403846029763894977076695766190681261807727780812244325054901617981249 : Int) * 860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449 = (386267486063293079947016450247251612105459403846029763894977076695766190681261807727780812244325054901617981249 : Int) * 860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449 := rfl
  have hBridge19 : (q11EdgeS001G012082P03LogP4 * (q11EdgeS001G012082P03LogY ^ 2)) = q11EdgeS001G012082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 4 q11EdgeS001G012082P03LogP4 q11EdgeS001G012082P03LogP5 q11EdgeS001G012082P03LogP4_exact hBridge19
theorem q11EdgeS001G012082P03LogP6_exact : (q11EdgeS001G012082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P03LogP6 := by
  have hBridge1 : q11EdgeS001G012082P03LogP6 = N3.frac (5061343161809650854480495862007654340970524444847811097749867287154931676306983726555249775298956691891211454478653736726510069360001) (834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161) := rfl
  have hBridge2 : q11EdgeS001G012082P03LogP5 = N3.frac (386267486063293079947016450247251612105459403846029763894977076695766190681261807727780812244325054901617981249) (860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449) := rfl
  have hBridge3 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hInt4 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge8 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge10 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge9.trans hBridge8
  have hInt11 : (860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386267486063293079947016450247251612105459403846029763894977076695766190681261807727780812244325054901617981249 : Int) * (13103207866116664221249 : Int) * (834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161 : Int) = (5061343161809650854480495862007654340970524444847811097749867287154931676306983726555249775298956691891211454478653736726510069360001 : Int) * 860100447466923020134969477678797625320838392393402198514957043670832707728733476698145429243681948626780645465962608449 * 970308497454878107917889 := rfl
  have hBridge15 : (q11EdgeS001G012082P03LogP5 * (q11EdgeS001G012082P03LogY ^ 2)) = N3.frac (5061343161809650854480495862007654340970524444847811097749867287154931676306983726555249775298956691891211454478653736726510069360001) (834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5061343161809650854480495862007654340970524444847811097749867287154931676306983726555249775298956691891211454478653736726510069360001 : Int) * 834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161 = (5061343161809650854480495862007654340970524444847811097749867287154931676306983726555249775298956691891211454478653736726510069360001 : Int) * 834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161 := rfl
  have hBridge19 : (q11EdgeS001G012082P03LogP5 * (q11EdgeS001G012082P03LogY ^ 2)) = q11EdgeS001G012082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03LogY ^ 2) 5 q11EdgeS001G012082P03LogP5 q11EdgeS001G012082P03LogP6 q11EdgeS001G012082P03LogP5_exact hBridge19
def q11EdgeS001G012082P03LogPositive : QI := ⟨((1267544218867 : Rat) / 1099511627776), ((158443027359 : Rat) / 137438953472)⟩
theorem q11EdgeS001G012082P03LogPositive_exact : logPos q11EdgeS001G012082P03LogArgument q11EdgeS001G012082P03LogK = q11EdgeS001G012082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P03LogArgument q11EdgeS001G012082P03LogK q11EdgeS001G012082P03LogDown q11EdgeS001G012082P03LogUp q11EdgeS001G012082P03LogY q11EdgeS001G012082P03LogH0 q11EdgeS001G012082P03LogP6 q11EdgeS001G012082P03LogPositive
    q11EdgeS001G012082P03LogDown_exact q11EdgeS001G012082P03LogUp_exact q11EdgeS001G012082P03LogY_exact q11EdgeS001G012082P03LogH0_exact q11EdgeS001G012082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P03LogDown = N3.frac (435286569695) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082P03LogUp = N3.frac (870573139391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P03LogY = N3.frac (-114469244193) (985042383583) := rfl
  have hBridge7 : q11EdgeS001G012082P03LogH0 = N3.frac (332641451428387677931595692844453004536729664227485729743607965407932197755153488215328333174991527081018253465341996066828) (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865) := rfl
  have hBridge8 : q11EdgeS001G012082P03LogP6 = N3.frac (5061343161809650854480495862007654340970524444847811097749867287154931676306983726555249775298956691891211454478653736726510069360001) (834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435286569695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435286569694 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985042383583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985042383582 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114469244193 : Int) * 1 < (0 : Int) * 985042383583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114469244192 rfl
  have hBridge16 : q11EdgeS001G012082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082P03LogY) = N3.frac (114469244193) (985042383583) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114469244193) (985042383583))
  have hInt18 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114469244193 : Int) * (332641451428387677931595692844453004536729664227485729743607965407932197755153488215328333174991527081018253465341996066828 : Int) * (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 : Int) = (-38077215532270057757424064514358713741827444772082960700443863473140487604021831066716166735879768114143050951014601410031779878929804 : Int) * 985042383583 * 331138672274765362751963248906337085748522781071459846428258461813270592475562388528785990258817550221310548504395604252865 := rfl
  have hBridge22 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0) = N3.frac (-38077215532270057757424064514358713741827444772082960700443863473140487604021831066716166735879768114143050951014601410031779878929804) (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38077215532270057757424064514358713741827444772082960700443863473140487604021831066716166735879768114143050951014601410031779878929804 : Int) * (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 : Int) = (-76154431064540115514848129028717427483654889544165921400887726946280975208043662133432333471759536228286101902029202820063559757859608 : Int) * 1 * 326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) = N3.frac (-76154431064540115514848129028717427483654889544165921400887726946280975208043662133432333471759536228286101902029202820063559757859608) (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (822079703009821375835861121627498697979257970959159727014648941550811970583335634516726020941481841462783833579712896719637783191112985776072017264518208863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114469244193 : Int) * (5061343161809650854480495862007654340970524444847811097749867287154931676306983726555249775298956691891211454478653736726510069360001 : Int) * (822079703009821375835861121627498697979257970959159727014648941550811970583335634516726020941481841462783833579712896719637783191112985776072017264518208863 : Int) = (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193 : Int) * 985042383583 * 834562772841898397044946599166073477130209060042290429050496623569518469178707782551869530789257323776135238455243252919230955303170278749644161 := rfl
  have hBridge32 : ((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) = N3.frac (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193) (822079703009821375835861121627498697979257970959159727014648941550811970583335634516726020941481841462783833579712896719637783191112985776072017264518208863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985042383583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114469244193 : Int) * (-114469244193 : Int) * (970308497454878107917889 : Int) = (13103207866116664221249 : Int) * 985042383583 * 985042383583 := rfl
  have hBridge37 : (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) = N3.frac (13103207866116664221249) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082P03LogY ^ 2) = (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogY) := pow_two q11EdgeS001G012082P03LogY
  have hBridge39 : (q11EdgeS001G012082P03LogY ^ 2) = N3.frac (13103207866116664221249) (970308497454878107917889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970308497454878107917889 - (13103207866116664221249 : Int) * 1) * (970308497454878107917889 : Int) = (957205289588761443696640 : Int) * 1 * 970308497454878107917889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2)) = N3.frac (957205289588761443696640) (970308497454878107917889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (822079703009821375835861121627498697979257970959159727014648941550811970583335634516726020941481841462783833579712896719637783191112985776072017264518208863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970308497454878107917889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (810978201518998800237751471534265149144888812240063377065288226231624815722432504358758791567137062110566724510125413637064188232507562017692265749550202880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (957205289588761443696640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193 : Int) * 970308497454878107917889 * (810978201518998800237751471534265149144888812240063377065288226231624815722432504358758791567137062110566724510125413637064188232507562017692265749550202880 : Int) = (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193 : Int) * 822079703009821375835861121627498697979257970959159727014648941550811970583335634516726020941481841462783833579712896719637783191112985776072017264518208863 * (957205289588761443696640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))) = N3.frac (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193) (810978201518998800237751471534265149144888812240063377065288226231624815722432504358758791567137062110566724510125413637064188232507562017692265749550202880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (810978201518998800237751471534265149144888812240063377065288226231624815722432504358758791567137062110566724510125413637064188232507562017692265749550202880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193 : Int) * (405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440 : Int) = (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193 : Int) * 1 * 810978201518998800237751471534265149144888812240063377065288226231624815722432504358758791567137062110566724510125413637064188232507562017692265749550202880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2)))) = N3.frac (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193) (405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G012082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G012082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G012082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((870573139391 : Int) * 549755813888 - (435286569695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G012082P03LogUp - q11EdgeS001G012082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870573139390 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435286569695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (870573139390 : Int) = (1 : Int) * 1099511627776 * (435286569695 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082P03LogUp - q11EdgeS001G012082P03LogDown) / q11EdgeS001G012082P03LogDown) = N3.frac (1) (870573139390) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76154431064540115514848129028717427483654889544165921400887726946280975208043662133432333471759536228286101902029202820063559757859608 : Int) * 405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440 - (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193 : Int) * 326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295) * (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) = (-7289542424104660515821546945604576414040767073979024183714537497956475144433560913507779312991785031965801281727789330374499592883402463085135102491536894573 : Int) * 326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 * 405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) = N3.frac (-7289542424104660515821546945604576414040767073979024183714537497956475144433560913507779312991785031965801281727789330374499592883402463085135102491536894573) (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7289542424104660515821546945604576414040767073979024183714537497956475144433560913507779312991785031965801281727789330374499592883402463085135102491536894573 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880) * (2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 : Int) = (3432679760411974520003148541595636475596244126612956129304328567029406574917025145148132566942472126344474520696398384230484407068321667888595176203612127015324209201496867 : Int) * 31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) + ((q11EdgeS001G012082P03LogK : Rat) * L2.lo)) = N3.frac (3432679760411974520003148541595636475596244126612956129304328567029406574917025145148132566942472126344474520696398384230484407068321667888595176203612127015324209201496867) (2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76154431064540115514848129028717427483654889544165921400887726946280975208043662133432333471759536228286101902029202820063559757859608 : Int) * 405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440 + (579368126333759635445598988983880215991691447292559849269864951326680326279414952626330025234804653142226546973315718095238813586243321695724193 : Int) * 326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295) * (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) = (-7289542424015437824366147961745954169737249520716303700831483281168915941929252143260749410287330208079641365143886442140608972296735685792853630950395368851 : Int) * 326185627034044749627241523115515000859394739987806881779166844232133248673086599874820088453842658753112551860830981766029711456715295 * 405489100759499400118875735767132574572444406120031688532644113115812407861216252179379395783568531055283362255062706818532094116253781008846132874775101440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) = N3.frac (-7289542424015437824366147961745954169737249520716303700831483281168915941929252143260749410287330208079641365143886442140608972296735685792853630950395368851) (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870573139390 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7289542424015437824366147961745954169737249520716303700831483281168915941929252143260749410287330208079641365143886442140608972296735685792853630950395368851 : Int) * 870573139390 + (1 : Int) * 31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880) * (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) = (-7289542423979573335392414184382766700105905777768757785884870698871181288742575956755401766336272544750538480667104194500305023238977735470398367933230765459 : Int) * 31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 * 870573139390 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) + ((q11EdgeS001G012082P03LogUp - q11EdgeS001G012082P03LogDown) / q11EdgeS001G012082P03LogDown)) = N3.frac (-7289542423979573335392414184382766700105905777768757785884870698871181288742575956755401766336272544750538480667104194500305023238977735470398367933230765459) (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7289542423979573335392414184382766700105905777768757785884870698871181288742575956755401766336272544750538480667104194500305023238977735470398367933230765459 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880) * (2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 : Int) = (3432679760423903763137797635484755873861431214579722945854948001159863378784843228927678604374774581297752797903902150257621038789027118372374194324588499866635158952656093 : Int) * 31222660758481453809153431654069208242078219271242440017013596709917555405313651417812213475334776891256818893639828425026971246951541137681152231357682810880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) + ((q11EdgeS001G012082P03LogUp - q11EdgeS001G012082P03LogDown) / q11EdgeS001G012082P03LogDown)) + ((q11EdgeS001G012082P03LogK : Rat) * L2.hi)) = N3.frac (3432679760423903763137797635484755873861431214579722945854948001159863378784843228927678604374774581297752797903902150257621038789027118372374194324588499866635158952656093) (2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267544218867 : Int) * 2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 ≤ (3432679760411974520003148541595636475596244126612956129304328567029406574917025145148132566942472126344474520696398384230484407068321667888595176203612127015324209201496867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1691669493795901216361366187652412918586624986589766997951621411500360356031936789754725536843921360785200290457939667613202005466865605168322695628689755517777410934177792 rfl
  have hInt115 : (3432679760411974520003148541595636475596244126612956129304328567029406574917025145148132566942472126344474520696398384230484407068321667888595176203612127015324209201496867 : Int) * 1099511627776 < ((1267544218867 : Int)+1) * 2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285955471727003542964942220519165321052487416444675905282249734693864517063923826720590842258287433928470334622152612300411432848672909701477131122798244482222589065822207 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) + ((q11EdgeS001G012082P03LogK : Rat) * L2.lo))) = N3.frac (1267544218867) 1099511627776 := root129_rdn_cert (1267544218867 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267544218872 : Int)-1) * 2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 < (3432679760423903763137797635484755873861431214579722945854948001159863378784843228927678604374774581297752797903902150257621038789027118372374194324588499866635158952656093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2897511168817980147645256596739585563547260031845146906894708385882494901546300275374959669674998781853943296284817079549433916659946443758855992803934531947400133154439167 rfl
  have hInt119 : (3432679760423903763137797635484755873861431214579722945854948001159863378784843228927678604374774581297752797903902150257621038789027118372374194324588499866635158952656093 : Int) * 1099511627776 ≤ (1267544218872 : Int) * 2977624965522904759326308408171578239639112403034442903233871146194224873095860616475316379102208794713670625080092279913613438315538514869799826751488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80113796704924611681051811431992676091852371189295996339162760311729971549560341100356709427210012859727328795275200364179521655592071110943833947553468052599866845560832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) + ((q11EdgeS001G012082P03LogUp - q11EdgeS001G012082P03LogDown) / q11EdgeS001G012082P03LogDown)) + ((q11EdgeS001G012082P03LogK : Rat) * L2.hi))) = N3.frac (1267544218872) 1099511627776 := root129_rup_cert (1267544218872 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082P03LogPositive.lo = N3.frac (1267544218867) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G012082P03LogPositive.hi = N3.frac (158443027359) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267544218867 : Int) * 1099511627776 = (1267544218867 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) + ((q11EdgeS001G012082P03LogK : Rat) * L2.lo))) = q11EdgeS001G012082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267544218872 : Int) * 137438953472 = (158443027359 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082P03LogY * q11EdgeS001G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P03LogY) * q11EdgeS001G012082P03LogP6) / ((1 : Rat) - (q11EdgeS001G012082P03LogY ^ 2))))) + ((q11EdgeS001G012082P03LogUp - q11EdgeS001G012082P03LogDown) / q11EdgeS001G012082P03LogDown)) + ((q11EdgeS001G012082P03LogK : Rat) * L2.hi))) = q11EdgeS001G012082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082P03LogValue : QI := ⟨((1267544218867 : Rat) / 1099511627776), ((158443027359 : Rat) / 137438953472)⟩
theorem q11EdgeS001G012082P03LogValue_exact : logI q11EdgeS001G012082P03LogArgument = q11EdgeS001G012082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P03LogArgument q11EdgeS001G012082P03LogK q11EdgeS001G012082P03LogPositive q11EdgeS001G012082P03LogValue q11EdgeS001G012082P03LogK_exact q11EdgeS001G012082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P03LogArgument = N3.frac (4964713503105664725819601487132820310395201) (1567576570609346010441888589377015376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1567576570609346010441888589377015376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567576570609346010441888589377015376562499 rfl
  have hInt7 : (0 : Int) * 1567576570609346010441888589377015376562500 < (4964713503105664725819601487132820310395201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4964713503105664725819601487132820310395200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P03LogPositive.lo = N3.frac (1267544218867) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082P03LogPositive.hi = N3.frac (158443027359) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G012082P03LogValue.lo = N3.frac (1267544218867) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082P03LogValue.hi = N3.frac (158443027359) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1267544218867 : Int) * 1099511627776 = (1267544218867 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082P03LogPositive.lo = q11EdgeS001G012082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158443027359 : Int) * 137438953472 = (158443027359 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G012082P03LogPositive.hi = q11EdgeS001G012082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P03AtanMagnitude : Rat := ((741725711170759894133 : Rat) / 38442204237500000000)
def q11EdgeS001G012082P03AtanReduced : Rat := ((38442204237500000000 : Rat) / 741725711170759894133)
def q11EdgeS001G012082P03AtanRatio : Rat := ((38442204237500000000 : Rat) / 741725711170759894133)
def q11EdgeS001G012082P03AtanDown : Rat := ((56985553985 : Rat) / 1099511627776)
def q11EdgeS001G012082P03AtanUp : Rat := ((28492776993 : Rat) / 549755813888)
def q11EdgeS001G012082P03AtanIndex : Nat := 0
theorem q11EdgeS001G012082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P03AtanArgument = q11EdgeS001G012082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P03AtanArgument = N3.frac (741725711170759894133) (38442204237500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38442204237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38442204237499999999 rfl
  have hInt5 : (0 : Int) * 38442204237500000000 ≤ (741725711170759894133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741725711170759894133 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P03AtanMagnitude = N3.frac (741725711170759894133) (38442204237500000000) := rfl
  have hInt8 : (38442204237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38442204237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741725711170759894133 : Int) * 38442204237500000000 = (741725711170759894133 : Int) * 38442204237500000000 := rfl
  have hBridge11 : q11EdgeS001G012082P03AtanArgument = q11EdgeS001G012082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P03AtanMagnitude = q11EdgeS001G012082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P03AtanMagnitude = N3.frac (741725711170759894133) (38442204237500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38442204237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38442204237499999999 rfl
  have hInt5 : (1 : Int) * 38442204237500000000 < (741725711170759894133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703283506933259894132 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38442204237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38442204237500000000 * (741725711170759894133 : Int) = (38442204237500000000 : Int) * 1 * (741725711170759894133 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P03AtanMagnitude) = N3.frac (38442204237500000000) (741725711170759894133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P03AtanReduced = N3.frac (38442204237500000000) (741725711170759894133) := rfl
  have hInt14 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38442204237500000000 : Int) * 741725711170759894133 = (38442204237500000000 : Int) * 741725711170759894133 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P03AtanMagnitude) = q11EdgeS001G012082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P03AtanIndex_exact : atIdx q11EdgeS001G012082P03AtanReduced = q11EdgeS001G012082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P03AtanReduced = N3.frac (38442204237500000000) (741725711170759894133) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (741725711170759894133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741725711170759894132 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38442204237500000000 : Int) * 8 < (1 : Int) * 741725711170759894133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434188077270759894132 rfl
  have hBridge13 : q11EdgeS001G012082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P03AtanIndex]
theorem q11EdgeS001G012082P03AtanRatio_exact : (q11EdgeS001G012082P03AtanReduced - (q11EdgeS001G012082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P03AtanReduced * ((q11EdgeS001G012082P03AtanIndex : Rat) / 4)) = q11EdgeS001G012082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P03AtanReduced = N3.frac (38442204237500000000) (741725711170759894133) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38442204237500000000 : Int) * 1 - (0 : Int) * 741725711170759894133) * (741725711170759894133 : Int) = (38442204237500000000 : Int) * 741725711170759894133 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P03AtanReduced - ((q11EdgeS001G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (38442204237500000000) (741725711170759894133) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38442204237500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 741725711170759894133 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P03AtanReduced * ((q11EdgeS001G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P03AtanReduced * ((q11EdgeS001G012082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38442204237500000000 : Int) * 1 * (741725711170759894133 : Int) = (38442204237500000000 : Int) * 741725711170759894133 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P03AtanReduced - ((q11EdgeS001G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P03AtanReduced * ((q11EdgeS001G012082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38442204237500000000) (741725711170759894133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P03AtanRatio = N3.frac (38442204237500000000) (741725711170759894133) := rfl
  have hInt35 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (741725711170759894133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38442204237500000000 : Int) * 741725711170759894133 = (38442204237500000000 : Int) * 741725711170759894133 := rfl
  have hBridge38 : ((q11EdgeS001G012082P03AtanReduced - ((q11EdgeS001G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P03AtanReduced * ((q11EdgeS001G012082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P03AtanDown_exact : rdn q11EdgeS001G012082P03AtanRatio = q11EdgeS001G012082P03AtanDown := by
  have hBridge1 : q11EdgeS001G012082P03AtanRatio = N3.frac (38442204237500000000) (741725711170759894133) := rfl
  have hInt2 : 0 < (741725711170759894133 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56985553985 : Int) * 741725711170759894133 ≤ (38442204237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487214400211043729995 rfl
  have hInt4 : (38442204237500000000 : Int) * 1099511627776 < ((56985553985 : Int)+1) * 741725711170759894133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254511310959716164137 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P03AtanRatio) = N3.frac (56985553985) 1099511627776 := root129_rdn_cert (56985553985 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56985553985 : Int) * 1099511627776 = (56985553985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P03AtanRatio) = q11EdgeS001G012082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P03AtanUp_exact : rup q11EdgeS001G012082P03AtanRatio = q11EdgeS001G012082P03AtanUp := by
  have hBridge1 : q11EdgeS001G012082P03AtanRatio = N3.frac (38442204237500000000) (741725711170759894133) := rfl
  have hInt2 : 0 < (741725711170759894133 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56985553986 : Int)-1) * 741725711170759894133 < (38442204237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487214400211043729994 rfl
  have hInt4 : (38442204237500000000 : Int) * 1099511627776 ≤ (56985553986 : Int) * 741725711170759894133 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254511310959716164138 rfl
  have hBridge5 : (rup q11EdgeS001G012082P03AtanRatio) = N3.frac (56985553986) 1099511627776 := root129_rup_cert (56985553986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P03AtanUp = N3.frac (28492776993) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56985553986 : Int) * 549755813888 = (28492776993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P03AtanRatio) = q11EdgeS001G012082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P03AtanH0 : Rat := ((1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G012082P03AtanH1 : Rat := ((492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G012082P03AtanH2 : Rat := ((1222080637205945257283251555991890838080421550978069666468326644886517005893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G012082P03AtanH3 : Rat := ((144387039131807313424958803337748024576283305684799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G012082P03AtanH4 : Rat := ((13268957835494124777345911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P03AtanP1 : Rat := ((3247353362977349380225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082P03AtanP2 : Rat := ((10545303864040300636399751943926191621050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082P03AtanP3 : Rat := ((34244327966509307370907559542482724478214979399929666407098890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082P03AtanP4 : Rat := ((111203433584943295409497550587146984675863884439675191401463445009133134542628812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082P03AtanP5 : Rat := ((361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082P03AtanP6 : Rat := ((1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082P03AtanH6_exact : hsum (-q11EdgeS001G012082P03AtanDown ^ 2) 6 0 = q11EdgeS001G012082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge8 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (-3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P03AtanH5_exact : hsum (-q11EdgeS001G012082P03AtanDown ^ 2) 5 1 = q11EdgeS001G012082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge8 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (-3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3247353362977349380225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH6)) = q11EdgeS001G012082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P03AtanDown ^ 2) 5 0 q11EdgeS001G012082P03AtanH6 q11EdgeS001G012082P03AtanH5 q11EdgeS001G012082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1bcc415b46ad2c3 : q11EdgeS001G012082P03AtanH4 = N3.frac (13268957835494124777345911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanH4_exact : hsum (-q11EdgeS001G012082P03AtanDown ^ 2) 4 2 = q11EdgeS001G012082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge8 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (-3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P03AtanH4 = N3.frac (13268957835494124777345911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1bcc415b46ad2c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3247353362977349380225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3247353362977349380225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH5) = N3.frac (-3247353362977349380225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3247353362977349380225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268957835494124777345911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH5)) = N3.frac (13268957835494124777345911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268957835494124777345911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268957835494124777345911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH5)) = q11EdgeS001G012082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P03AtanDown ^ 2) 4 1 q11EdgeS001G012082P03AtanH5 q11EdgeS001G012082P03AtanH4 q11EdgeS001G012082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43a8f6974010c079 : q11EdgeS001G012082P03AtanH3 = N3.frac (144387039131807313424958803337748024576283305684799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanH3_exact : hsum (-q11EdgeS001G012082P03AtanDown ^ 2) 3 3 = q11EdgeS001G012082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge8 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (-3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P03AtanH3 = N3.frac (144387039131807313424958803337748024576283305684799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43a8f6974010c079
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P03AtanH4 = N3.frac (13268957835494124777345911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1bcc415b46ad2c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3247353362977349380225 : Int) * (13268957835494124777345911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43088994850296496743713585880570624236288009975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH4) = N3.frac (-43088994850296496743713585880570624236288009975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43088994850296496743713585880570624236288009975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144387039131807313424958803337748024576283305684799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH4)) = N3.frac (144387039131807313424958803337748024576283305684799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144387039131807313424958803337748024576283305684799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144387039131807313424958803337748024576283305684799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH4)) = q11EdgeS001G012082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P03AtanDown ^ 2) 3 2 q11EdgeS001G012082P03AtanH4 q11EdgeS001G012082P03AtanH3 q11EdgeS001G012082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cbfe4c4c4c5efb1f : q11EdgeS001G012082P03AtanH2 = N3.frac (1222080637205945257283251555991890838080421550978069666468326644886517005893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanH2_exact : hsum (-q11EdgeS001G012082P03AtanDown ^ 2) 2 4 = q11EdgeS001G012082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge8 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (-3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P03AtanH2 = N3.frac (1222080637205945257283251555991890838080421550978069666468326644886517005893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbfe4c4c4c5efb1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P03AtanH3 = N3.frac (144387039131807313424958803337748024576283305684799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43a8f6974010c079
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3247353362977349380225 : Int) * (144387039131807313424958803337748024576283305684799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-468875737095016623594722404590338677604957911346854301989290521853699775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH3) = N3.frac (-468875737095016623594722404590338677604957911346854301989290521853699775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-468875737095016623594722404590338677604957911346854301989290521853699775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222080637205945257283251555991890838080421550978069666468326644886517005893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH3)) = N3.frac (1222080637205945257283251555991890838080421550978069666468326644886517005893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222080637205945257283251555991890838080421550978069666468326644886517005893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222080637205945257283251555991890838080421550978069666468326644886517005893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH3)) = q11EdgeS001G012082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P03AtanDown ^ 2) 2 3 q11EdgeS001G012082P03AtanH3 q11EdgeS001G012082P03AtanH2 q11EdgeS001G012082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d9f7da7c6a64a63f : q11EdgeS001G012082P03AtanH1 = N3.frac (492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanH1_exact : hsum (-q11EdgeS001G012082P03AtanDown ^ 2) 1 5 = q11EdgeS001G012082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge8 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (-3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P03AtanH1 = N3.frac (492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d9f7da7c6a64a63f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P03AtanH2 = N3.frac (1222080637205945257283251555991890838080421550978069666468326644886517005893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbfe4c4c4c5efb1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3247353362977349380225 : Int) * (1222080637205945257283251555991890838080421550978069666468326644886517005893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-793705533412045674196985119906612406659779189133928950246257765575220523705899684686889244533185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH2) = N3.frac (-793705533412045674196985119906612406659779189133928950246257765575220523705899684686889244533185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-793705533412045674196985119906612406659779189133928950246257765575220523705899684686889244533185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH2)) = N3.frac (492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH2)) = q11EdgeS001G012082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P03AtanDown ^ 2) 1 4 q11EdgeS001G012082P03AtanH2 q11EdgeS001G012082P03AtanH1 q11EdgeS001G012082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c45bdd212d429b96 : q11EdgeS001G012082P03AtanH0 = N3.frac (1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanH0_exact : hsum (-q11EdgeS001G012082P03AtanDown ^ 2) 0 6 = q11EdgeS001G012082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge8 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (-3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P03AtanH0 = N3.frac (1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c45bdd212d429b96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P03AtanH1 = N3.frac (492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d9f7da7c6a64a63f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3247353362977349380225 : Int) * (492619299764318183359053029005259926066564965475252860907520353641357536131622067370617352837815871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1599708939757205627680283171952182723137330913433662896770091497663814485874013004855238632322027674600477788464518550975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH1) = N3.frac (-1599708939757205627680283171952182723137330913433662896770091497663814485874013004855238632322027674600477788464518550975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1599708939757205627680283171952182723137330913433662896770091497663814485874013004855238632322027674600477788464518550975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH1)) = N3.frac (1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P03AtanDown ^ 2)) * q11EdgeS001G012082P03AtanH1)) = q11EdgeS001G012082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P03AtanDown ^ 2) 0 5 q11EdgeS001G012082P03AtanH1 q11EdgeS001G012082P03AtanH0 q11EdgeS001G012082P03AtanH1_exact hBridge33
theorem q11EdgeS001G012082P03AtanP0_exact : (q11EdgeS001G012082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_93609d08314df46a : q11EdgeS001G012082P03AtanP1 = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanP1_exact : (q11EdgeS001G012082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P03AtanP1 = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93609d08314df46a
  have hBridge2 : q11EdgeS001G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge10 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3247353362977349380225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P03AtanP0 * (q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3247353362977349380225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3247353362977349380225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P03AtanP0 * (q11EdgeS001G012082P03AtanDown ^ 2)) = q11EdgeS001G012082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03AtanDown ^ 2) 0 q11EdgeS001G012082P03AtanP0 q11EdgeS001G012082P03AtanP1 q11EdgeS001G012082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c5a6af3b1641965 : q11EdgeS001G012082P03AtanP2 = N3.frac (10545303864040300636399751943926191621050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanP2_exact : (q11EdgeS001G012082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P03AtanP2 = N3.frac (10545303864040300636399751943926191621050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c5a6af3b1641965
  have hBridge2 : q11EdgeS001G012082P03AtanP1 = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93609d08314df46a
  have hBridge3 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge10 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3247353362977349380225 : Int) * (3247353362977349380225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10545303864040300636399751943926191621050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P03AtanP1 * (q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (10545303864040300636399751943926191621050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10545303864040300636399751943926191621050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10545303864040300636399751943926191621050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P03AtanP1 * (q11EdgeS001G012082P03AtanDown ^ 2)) = q11EdgeS001G012082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03AtanDown ^ 2) 1 q11EdgeS001G012082P03AtanP1 q11EdgeS001G012082P03AtanP2 q11EdgeS001G012082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cfa57fc8125bd016 : q11EdgeS001G012082P03AtanP3 = N3.frac (34244327966509307370907559542482724478214979399929666407098890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanP3_exact : (q11EdgeS001G012082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P03AtanP3 = N3.frac (34244327966509307370907559542482724478214979399929666407098890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfa57fc8125bd016
  have hBridge2 : q11EdgeS001G012082P03AtanP2 = N3.frac (10545303864040300636399751943926191621050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c5a6af3b1641965
  have hBridge3 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge10 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10545303864040300636399751943926191621050625 : Int) * (3247353362977349380225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34244327966509307370907559542482724478214979399929666407098890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P03AtanP2 * (q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (34244327966509307370907559542482724478214979399929666407098890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34244327966509307370907559542482724478214979399929666407098890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34244327966509307370907559542482724478214979399929666407098890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P03AtanP2 * (q11EdgeS001G012082P03AtanDown ^ 2)) = q11EdgeS001G012082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03AtanDown ^ 2) 2 q11EdgeS001G012082P03AtanP2 q11EdgeS001G012082P03AtanP3 q11EdgeS001G012082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_15e3fb769c8aeb3d : q11EdgeS001G012082P03AtanP4 = N3.frac (111203433584943295409497550587146984675863884439675191401463445009133134542628812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanP4_exact : (q11EdgeS001G012082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P03AtanP4 = N3.frac (111203433584943295409497550587146984675863884439675191401463445009133134542628812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15e3fb769c8aeb3d
  have hBridge2 : q11EdgeS001G012082P03AtanP3 = N3.frac (34244327966509307370907559542482724478214979399929666407098890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfa57fc8125bd016
  have hBridge3 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge10 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34244327966509307370907559542482724478214979399929666407098890625 : Int) * (3247353362977349380225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (111203433584943295409497550587146984675863884439675191401463445009133134542628812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P03AtanP3 * (q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (111203433584943295409497550587146984675863884439675191401463445009133134542628812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111203433584943295409497550587146984675863884439675191401463445009133134542628812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (111203433584943295409497550587146984675863884439675191401463445009133134542628812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P03AtanP3 * (q11EdgeS001G012082P03AtanDown ^ 2)) = q11EdgeS001G012082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03AtanDown ^ 2) 3 q11EdgeS001G012082P03AtanP3 q11EdgeS001G012082P03AtanP4 q11EdgeS001G012082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d07348778f64576 : q11EdgeS001G012082P03AtanP5 = N3.frac (361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanP5_exact : (q11EdgeS001G012082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P03AtanP5 = N3.frac (361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d07348778f64576
  have hBridge2 : q11EdgeS001G012082P03AtanP4 = N3.frac (111203433584943295409497550587146984675863884439675191401463445009133134542628812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15e3fb769c8aeb3d
  have hBridge3 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge10 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111203433584943295409497550587146984675863884439675191401463445009133134542628812890625 : Int) * (3247353362977349380225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P03AtanP4 * (q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P03AtanP4 * (q11EdgeS001G012082P03AtanDown ^ 2)) = q11EdgeS001G012082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03AtanDown ^ 2) 4 q11EdgeS001G012082P03AtanP4 q11EdgeS001G012082P03AtanP5 q11EdgeS001G012082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ae00e6bca17f36c2 : q11EdgeS001G012082P03AtanP6 = N3.frac (1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanP6_exact : (q11EdgeS001G012082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P03AtanP6 = N3.frac (1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ae00e6bca17f36c2
  have hBridge2 : q11EdgeS001G012082P03AtanP5 = N3.frac (361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d07348778f64576
  have hBridge3 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56985553985 : Int) * (56985553985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3247353362977349380225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P03AtanDown ^ 2) = (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanDown) := pow_two q11EdgeS001G012082P03AtanDown
  have hBridge10 : (q11EdgeS001G012082P03AtanDown ^ 2) = N3.frac (3247353362977349380225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361116844026693929820527317290178353320332755713491858959113379587039152300273646368189841152129834462890625 : Int) * (3247353362977349380225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P03AtanP5 * (q11EdgeS001G012082P03AtanDown ^ 2)) = N3.frac (1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P03AtanP5 * (q11EdgeS001G012082P03AtanDown ^ 2)) = q11EdgeS001G012082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P03AtanDown ^ 2) 5 q11EdgeS001G012082P03AtanP5 q11EdgeS001G012082P03AtanP6 q11EdgeS001G012082P03AtanP5_exact hBridge19
def q11EdgeS001G012082P03AtanSeries : QI := ⟨((1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Rat) / (9009 * 2 ^ 520)), ((1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G012082P03AtanShifted : QI := ⟨((1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Rat) / (9009 * 2 ^ 520)), ((1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G012082P03AtanPositive : QI := ⟨((4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G012082P03AtanValue : QI := ⟨((417543553497 : Rat) / 274877906944), ((835087106995 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7bea48bfa14a8c91 : q11EdgeS001G012082P03AtanSeries.lo = N3.frac (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2459a2e5cc0999d : q11EdgeS001G012082P03AtanSeries.hi = N3.frac (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanSeries_exact : atser q11EdgeS001G012082P03AtanRatio = q11EdgeS001G012082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P03AtanRatio q11EdgeS001G012082P03AtanDown q11EdgeS001G012082P03AtanUp q11EdgeS001G012082P03AtanH0 q11EdgeS001G012082P03AtanP6 q11EdgeS001G012082P03AtanSeries
    q11EdgeS001G012082P03AtanDown_exact q11EdgeS001G012082P03AtanUp_exact q11EdgeS001G012082P03AtanH0_exact q11EdgeS001G012082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P03AtanDown = N3.frac (56985553985) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082P03AtanUp = N3.frac (28492776993) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G012082P03AtanH0 = N3.frac (1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c45bdd212d429b96
  have hBridge7 : q11EdgeS001G012082P03AtanP6 = N3.frac (1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ae00e6bca17f36c2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (56985553985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56985553985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (56985553985 : Int) * (1787899456574470447003871703026135046187348783517218231494876842585004987571796934873488991190813489510480420388649494358593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (101884441002376648830526212436809706540409632527144517707877531564054148670766888295690736052807291542565713219342880442014554350143105 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanH0) = N3.frac (101884441002376648830526212436809706540409632527144517707877531564054148670766888295690736052807291542565713219342880442014554350143105) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56985553985 : Int) * (1172673997877851474445978746080963424270644177322270786637854249765426338002821540997222201895465934808746628983069248105712890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (66825477412874080632853169800959348394585253017524174654739859994569376170800644006818096521154643354772321676101458288921460915621337890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanP6) = N3.frac (66825477412874080632853169800959348394585253017524174654739859994569376170800644006818096521154643354772321676101458288921460915621337890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (66825477412874080632853169800959348394585253017524174654739859994569376170800644006818096521154643354772321676101458288921460915621337890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (66825477412874080632853169800959348394585253017524174654739859994569376170800644006818096521154643354772321676101458288921460915621337890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanP6) / (13 : Rat)) = N3.frac (66825477412874080632853169800959348394585253017524174654739859994569376170800644006818096521154643354772321676101458288921460915621337890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((101884441002376648830526212436809706540409632527144517707877531564054148670766888295690736052807291542565713219342880442014554350143105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (66825477412874080632853169800959348394585253017524174654739859994569376170800644006818096521154643354772321676101458288921460915621337890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanH0) - ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanP6) / (13 : Rat))) = N3.frac (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((101884441002376648830526212436809706540409632527144517707877531564054148670766888295690736052807291542565713219342880442014554350143105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (66825477412874080632853169800959348394585253017524174654739859994569376170800644006818096521154643354772321676101458288921460915621337890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1601219507482094819603987566866087377411030727202184090905081201955125017001004551360254359547389623622351929617890380697729021052083450831782582954842213317365 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanH0) + ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanP6) / (13 : Rat))) = N3.frac (1601219507482094819603987566866087377411030727202184090905081201955125017001004551360254359547389623622351929617890380697729021052083450831782582954842213317365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28492776993 : Int) * 1099511627776 - (56985553985 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G012082P03AtanUp - q11EdgeS001G012082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1601219507482094819603987566866087377411030727202184090905081201955125017001004551360254359547389623622351929617890380697729021052083450831782582954842213317365 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanH0) + ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P03AtanUp - q11EdgeS001G012082P03AtanDown)) = N3.frac (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P03AtanSeries.lo = N3.frac (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bea48bfa14a8c91
  have hBridge52 : q11EdgeS001G012082P03AtanSeries.hi = N3.frac (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2459a2e5cc0999d
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanH0) - ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanP6) / (13 : Rat))) = q11EdgeS001G012082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanH0) + ((q11EdgeS001G012082P03AtanDown * q11EdgeS001G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P03AtanUp - q11EdgeS001G012082P03AtanDown)) = q11EdgeS001G012082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4dae62ee62a353ae : q11EdgeS001G012082P03AtanShifted.lo = N3.frac (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b84fe736765de1d5 : q11EdgeS001G012082P03AtanShifted.hi = N3.frac (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanShifted_exact : atanS q11EdgeS001G012082P03AtanReduced = q11EdgeS001G012082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P03AtanReduced q11EdgeS001G012082P03AtanRatio q11EdgeS001G012082P03AtanIndex q11EdgeS001G012082P03AtanSeries q11EdgeS001G012082P03AtanShifted
    q11EdgeS001G012082P03AtanIndex_exact q11EdgeS001G012082P03AtanRatio_exact q11EdgeS001G012082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P03AtanSeries.lo = N3.frac (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bea48bfa14a8c91
  have hBridge5 : q11EdgeS001G012082P03AtanSeries.hi = N3.frac (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2459a2e5cc0999d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P03AtanSeries.lo) = N3.frac (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P03AtanSeries.hi) = N3.frac (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P03AtanShifted.lo = N3.frac (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dae62ee62a353ae
  have hBridge17 : q11EdgeS001G012082P03AtanShifted.hi = N3.frac (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b84fe736765de1d5
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P03AtanSeries.lo) = q11EdgeS001G012082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P03AtanSeries.hi) = q11EdgeS001G012082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7fe19fe48ea12cf2 : q11EdgeS001G012082P03AtanPositive.lo = N3.frac (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80928d43f9404a6d : q11EdgeS001G012082P03AtanPositive.hi = N3.frac (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P03AtanPositive_exact : atanP q11EdgeS001G012082P03AtanMagnitude = q11EdgeS001G012082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P03AtanMagnitude q11EdgeS001G012082P03AtanReduced q11EdgeS001G012082P03AtanShifted q11EdgeS001G012082P03AtanPositive
    q11EdgeS001G012082P03AtanReduced_exact q11EdgeS001G012082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P03AtanMagnitude = N3.frac (741725711170759894133) (38442204237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38442204237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38442204237499999999 rfl
  have hInt7 : (1 : Int) * 38442204237500000000 < (741725711170759894133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703283506933259894132 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P03AtanShifted.lo = N3.frac (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dae62ee62a353ae
  have hBridge24 : q11EdgeS001G012082P03AtanShifted.hi = N3.frac (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b84fe736765de1d5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1601219507510218652293784340878604186854237362450673211572349927053215162050269525355281628019053461304850928786069261520201773317748541644677291117166581512949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P03AtanShifted.hi) = N3.frac (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1601219507482094726983875872622611620276537383072527216009920519666618945531558598887098986817697030172470151297554690983291177975462262386637753903667896911115 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P03AtanShifted.lo) = N3.frac (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P03AtanPositive.lo = N3.frac (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fe19fe48ea12cf2
  have hBridge46 : q11EdgeS001G012082P03AtanPositive.hi = N3.frac (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80928d43f9404a6d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P03AtanShifted.hi) = q11EdgeS001G012082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P03AtanShifted.lo) = q11EdgeS001G012082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P03AtanValue_exact : atanI q11EdgeS001G012082P03AtanArgument = q11EdgeS001G012082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P03AtanArgument q11EdgeS001G012082P03AtanMagnitude q11EdgeS001G012082P03AtanPositive q11EdgeS001G012082P03AtanValue
    q11EdgeS001G012082P03AtanMagnitude_exact q11EdgeS001G012082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P03AtanArgument = N3.frac (741725711170759894133) (38442204237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38442204237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38442204237499999999 rfl
  have hInt7 : (0 : Int) * 38442204237500000000 ≤ (741725711170759894133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741725711170759894133 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P03AtanPositive.lo = N3.frac (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fe19fe48ea12cf2
  have hBridge10 : q11EdgeS001G012082P03AtanPositive.hi = N3.frac (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80928d43f9404a6d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1670174213988 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 295964935932836843760277570789504149352917361237410160876429644771630726864688956600930358296130476208225703602163586433061925711682714952443174422491838400112748749737951232 rfl
  have hInt13 : (4479570403767983379878319431589753333844398166861752932849419455994884228523491469842544703713575429691327700634859118569221424707609132929088706826718302328820103300677249307 : Int) * 1099511627776 < ((1670174213988 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2653032662720797366934605027082479926879055458042786907969067548746176210316282349893407667880276578969008110128355281539141900710505435649300496082776999999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P03AtanPositive.lo) = N3.frac (1670174213988) 1099511627776 := root129_rdn_cert (1670174213988 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1670174213990 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295974664067746584080823607191409997060030312867051455524470663528089414377843673849718134708149051054638414228256154183131752883294449226438432781802923705878453218101428223 rfl
  have hInt17 : (4479570403770665486417523158697400678803979526736998663659430391199778657978466381506333407398327907295841930122784856021860694680944485529489690368991089681582582944707499749 : Int) * 1099511627776 ≤ (1670174213990 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2653022934585887626614058990680574079171942506413145613321026529989717522803127632644619891468258004122595399502262713789072073538893701375305237723465914694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G012082P03AtanPositive.hi) = N3.frac (1670174213990) 1099511627776 := root129_rup_cert (1670174213990 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P03AtanValue.lo = N3.frac (417543553497) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G012082P03AtanValue.hi = N3.frac (835087106995) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670174213988 : Int) * 274877906944 = (417543553497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P03AtanPositive.lo) = q11EdgeS001G012082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670174213990 : Int) * 549755813888 = (835087106995 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P03AtanPositive.hi) = q11EdgeS001G012082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P03 : EV := ⟨⟨((-673896055197 : Rat) / 1099511627776), ((-673896055191 : Rat) / 1099511627776)⟩, ⟨((1267544218867 : Rat) / 2199023255552), ((158443027359 : Rat) / 274877906944)⟩, ⟨((417543553497 : Rat) / 274877906944), ((835087106995 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G012082P03AtU_exact : edge q11EdgeS001G012082P03U q11EdgeS001G012082Y = q11EdgeS001G012082P03 := by
  refine q11Edge082_exact q11EdgeS001G012082P03U q11EdgeS001G012082Y q11EdgeS001G012082P03LogArgument q11EdgeS001G012082P03AtanArgument q11EdgeS001G012082P03LogValue q11EdgeS001G012082P03AtanValue q11EdgeS001G012082P03
    q11EdgeS001G012082P03LogArgument_exact q11EdgeS001G012082P03AtanArgument_exact q11EdgeS001G012082P03LogValue_exact q11EdgeS001G012082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P03U = N3.frac (2225177133512279682399) (1252028981537306911250) := rfl
  have hBridge5 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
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
  have hInt17 : 0 < (1252028981537306911250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252028981537306911249 rfl
  have hInt18 : (0 : Int) * 1252028981537306911250 ≤ (2225177133512279682399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225177133512279682399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P03LogValue.lo = N3.frac (1267544218867) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082P03LogValue.hi = N3.frac (158443027359) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1267544218867 : Int) * (2199023255552 : Int) = (1267544218867 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.lo) = N3.frac (1267544218867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158443027359 : Int) * (274877906944 : Int) = (158443027359 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.hi) = N3.frac (158443027359) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P03AtanValue.lo = N3.frac (417543553497) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G012082P03AtanValue.hi = N3.frac (835087106995) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1267544218867 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931479036685 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.lo) - (1 : Rat)) = N3.frac (-931479036685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252028981537306911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550648169405124709143912906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2225177133512279682399 : Int) * (-931479036685 : Int) * (550648169405124709143912906752000 : Int) = (-414541170555501581835863653961463 : Int) * 1252028981537306911250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.lo) - (1 : Rat))) = N3.frac (-414541170555501581835863653961463) (550648169405124709143912906752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (417543553497 : Int) * (2150969411738768395093409792 : Int) = (300961773029684650191328125 : Int) * 1001623185229845529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P03AtanValue.lo) = N3.frac (300961773029684650191328125) (2150969411738768395093409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550648169405124709143912906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550648169405124709143912906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-414541170555501581835863653961463 : Int) * 2150969411738768395093409792 + (300961773029684650191328125 : Int) * 550648169405124709143912906752000) * (550648169405124709143912906752000 : Int) = (-337494956659902311386883653961463 : Int) * 550648169405124709143912906752000 * 2150969411738768395093409792 := rfl
  have hBridge57 : ((q11EdgeS001G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P03AtanValue.lo)) = N3.frac (-337494956659902311386883653961463) (550648169405124709143912906752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158443027359 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116434879585 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.hi) - (1 : Rat)) = N3.frac (-116434879585) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252028981537306911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68831021175640588642989113344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2225177133512279682399 : Int) * (-116434879585 : Int) * (68831021175640588642989113344000 : Int) = (-51817646319159550587793921784883 : Int) * 1252028981537306911250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.hi) - (1 : Rat))) = N3.frac (-51817646319159550587793921784883) (68831021175640588642989113344000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (835087106995 : Int) * (4301938823477536790186819584 : Int) = (601923546060090091712109375 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P03AtanValue.hi) = N3.frac (601923546060090091712109375) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68831021175640588642989113344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68831021175640588642989113344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-51817646319159550587793921784883 : Int) * 4301938823477536790186819584 + (601923546060090091712109375 : Int) * 68831021175640588642989113344000) * (68831021175640588642989113344000 : Int) = (-42186869582198109120400171784883 : Int) * 68831021175640588642989113344000 * 4301938823477536790186819584 := rfl
  have hBridge77 : ((q11EdgeS001G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P03AtanValue.hi)) = N3.frac (-42186869582198109120400171784883) (68831021175640588642989113344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550648169405124709143912906752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-673896055197 : Int) * 550648169405124709143912906752000 ≤ (-337494956659902311386883653961463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243165225777636362011612085747712 rfl
  have hInt80 : (-337494956659902311386883653961463 : Int) * 1099511627776 < ((-673896055197 : Int)+1) * 550648169405124709143912906752000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307482943627488347132300821004287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P03AtanValue.lo))) = N3.frac (-673896055197) 1099511627776 := root129_rdn_cert (-673896055197 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68831021175640588642989113344000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-673896055191 : Int)-1) * 68831021175640588642989113344000 < (-42186869582198109120400171784883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4746859030695462216633042337791 rfl
  have hInt84 : (-42186869582198109120400171784883 : Int) * 1099511627776 ≤ (-673896055191 : Int) * 68831021175640588642989113344000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64084162144945126426356071006208 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P03AtanValue.hi))) = N3.frac (-673896055191) 1099511627776 := root129_rup_cert (-673896055191 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P03.g.lo = N3.frac (-673896055197) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-673896055197 : Int) * 1099511627776 = (-673896055197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P03AtanValue.lo))) = q11EdgeS001G012082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P03.g.hi = N3.frac (-673896055191) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-673896055191 : Int) * 1099511627776 = (-673896055191 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P03AtanValue.hi))) = q11EdgeS001G012082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P03.l.lo = N3.frac (1267544218867) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1267544218867 : Int) * 2199023255552 = (1267544218867 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.lo) = q11EdgeS001G012082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P03.l.hi = N3.frac (158443027359) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158443027359 : Int) * 274877906944 = (158443027359 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P03LogValue.hi) = q11EdgeS001G012082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P03.a.lo = N3.frac (417543553497) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417543553497 : Int) * 274877906944 = (417543553497 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G012082P03AtanValue.lo = q11EdgeS001G012082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P03.a.hi = N3.frac (835087106995) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (835087106995 : Int) * 549755813888 = (835087106995 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G012082P03AtanValue.hi = q11EdgeS001G012082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P03_exact : edge (q11EdgeS001G012082X - pinnedEdge 3) q11EdgeS001G012082Y = q11EdgeS001G012082P03 := by
  rw [q11EdgeS001G012082P03U_exact]
  exact q11EdgeS001G012082P03AtU_exact

end Li2Lean.P0.Q11Data
end
