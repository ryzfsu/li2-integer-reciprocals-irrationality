/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G005.Coordinates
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
def q11EdgeS000G005082P07U : Rat := ((12513450265339159643 : Rat) / 9765798784238425625)
def q11EdgeS000G005082P07LogArgument : Rat := ((156595337366600354992064191615939887449 : Rat) / 95370825894232712013455726778656640625)
def q11EdgeS000G005082P07AtanArgument : Rat := ((291010471286957201 : Rat) / 2193927343750000)
theorem q11EdgeS000G005082P07U_exact : q11EdgeS000G005082X - pinnedEdge 7 = q11EdgeS000G005082P07U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9765798784238425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (36 : Int) * 78126390273907405000) * (9765798784238425625 : Int) = (12513450265339159643 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 7) = N3.frac (12513450265339159643) (9765798784238425625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P07U = N3.frac (12513450265339159643) (9765798784238425625) := rfl
  have hInt9 : (9765798784238425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9765798784238425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12513450265339159643 : Int) * 9765798784238425625 = (12513450265339159643 : Int) * 9765798784238425625 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 7) = q11EdgeS000G005082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P07LogArgument_exact : q11EdgeS000G005082P07U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P07LogArgument := by
  have hBridge1 : q11EdgeS000G005082P07U = N3.frac (12513450265339159643) (9765798784238425625) := rfl
  have hInt2 : (9765798784238425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9765798784238425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12513450265339159643 : Int) * (12513450265339159643 : Int) * (95370825894232712013455726778656640625 : Int) = (156586437543116684874266340053439887449 : Int) * 9765798784238425625 * 9765798784238425625 := rfl
  have hBridge6 : (q11EdgeS000G005082P07U * q11EdgeS000G005082P07U) = N3.frac (156586437543116684874266340053439887449) (95370825894232712013455726778656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07U ^ 2) = (q11EdgeS000G005082P07U * q11EdgeS000G005082P07U) := pow_two q11EdgeS000G005082P07U
  have hBridge8 : (q11EdgeS000G005082P07U ^ 2) = N3.frac (156586437543116684874266340053439887449) (95370825894232712013455726778656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt10 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150942201250000 : Int) * (150942201250000 : Int) * (244149314289235742754446660553361 : Int) = (22783548118195501562500000000 : Int) * 15625278054781481 * 15625278054781481 := rfl
  have hBridge14 : (q11EdgeS000G005082Y * q11EdgeS000G005082Y) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G005082Y ^ 2) = (q11EdgeS000G005082Y * q11EdgeS000G005082Y) := pow_two q11EdgeS000G005082Y
  have hBridge16 : (q11EdgeS000G005082Y ^ 2) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := hBridge15.trans hBridge14
  have hInt17 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((156586437543116684874266340053439887449 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 95370825894232712013455726778656640625) * (95370825894232712013455726778656640625 : Int) = (156595337366600354992064191615939887449 : Int) * 95370825894232712013455726778656640625 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P07U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (156595337366600354992064191615939887449) (95370825894232712013455726778656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P07LogArgument = N3.frac (156595337366600354992064191615939887449) (95370825894232712013455726778656640625) := rfl
  have hInt23 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156595337366600354992064191615939887449 : Int) * 95370825894232712013455726778656640625 = (156595337366600354992064191615939887449 : Int) * 95370825894232712013455726778656640625 := rfl
  have hBridge26 : ((q11EdgeS000G005082P07U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P07AtanArgument_exact : q11EdgeS000G005082P07U / q11EdgeS000G005082Y = q11EdgeS000G005082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P07U = N3.frac (12513450265339159643) (9765798784238425625) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (9765798784238425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2193927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12513450265339159643 : Int) * 15625278054781481 * (2193927343750000 : Int) = (291010471286957201 : Int) * 9765798784238425625 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P07U / q11EdgeS000G005082Y) = N3.frac (291010471286957201) (2193927343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P07AtanArgument = N3.frac (291010471286957201) (2193927343750000) := rfl
  have hInt10 : (2193927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2193927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291010471286957201 : Int) * 2193927343750000 = (291010471286957201 : Int) * 2193927343750000 := rfl
  have hBridge13 : (q11EdgeS000G005082P07U / q11EdgeS000G005082Y) = q11EdgeS000G005082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P07LogK : Int := 1
def q11EdgeS000G005082P07LogDown : Rat := ((902678532327 : Rat) / 1099511627776)
def q11EdgeS000G005082P07LogUp : Rat := ((112834816541 : Rat) / 137438953472)
def q11EdgeS000G005082P07LogY : Rat := ((-196833095449 : Rat) / 2002190160103)
theorem q11EdgeS000G005082P07LogK_exact : logRed q11EdgeS000G005082P07LogArgument = q11EdgeS000G005082P07LogK := by
  have hBridge1 : q11EdgeS000G005082P07LogArgument = N3.frac (156595337366600354992064191615939887449) (95370825894232712013455726778656640625) := rfl
  have hInt2 : (95370825894232712013455726778656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23542905018967981298932741428580702451 : Int) * 156595337366600354992064191615939887449 + (38656571540270821350403920943802518844 : Int) * 95370825894232712013455726778656640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P07LogArgument.num = (156595337366600354992064191615939887449 : Int) ∧ q11EdgeS000G005082P07LogArgument.den = (95370825894232712013455726778656640625 : Nat) := N3.canonical hInt2 (-23542905018967981298932741428580702451) (38656571540270821350403920943802518844) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 156595337366600354992064191615939887449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (156595337366600354992064191615939887449 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 156595337366600354992064191615939887449 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 95370825894232712013455726778656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (95370825894232712013455726778656640625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 95370825894232712013455726778656640625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156595337366600354992064191615939887449 : Int) * 1 * (95370825894232712013455726778656640625 : Int) = (156595337366600354992064191615939887449 : Int) * 95370825894232712013455726778656640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P07LogArgument / pow2z (0 : Int)) = N3.frac (156595337366600354992064191615939887449) (95370825894232712013455726778656640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (95370825894232712013455726778656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95370825894232712013455726778656640624 rfl
  have hInt41 : (4 : Int) * 95370825894232712013455726778656640625 < (156595337366600354992064191615939887449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88302708522870216922369667733193099846 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G005082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 156595337366600354992064191615939887449 : Int) - (Nat.log2 95370825894232712013455726778656640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G005082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G005082P07LogDown_exact : rdn (q11EdgeS000G005082P07LogArgument / pow2z q11EdgeS000G005082P07LogK) = q11EdgeS000G005082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogArgument = N3.frac (156595337366600354992064191615939887449) (95370825894232712013455726778656640625) := rfl
  have hInt10 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190741651788465424026911453557313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156595337366600354992064191615939887449 : Int) * 1 * (190741651788465424026911453557313281250 : Int) = (156595337366600354992064191615939887449 : Int) * 95370825894232712013455726778656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P07LogArgument / pow2z q11EdgeS000G005082P07LogK) = N3.frac (156595337366600354992064191615939887449) (190741651788465424026911453557313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (190741651788465424026911453557313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902678532327 : Int) * 190741651788465424026911453557313281250 ≤ (156595337366600354992064191615939887449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42969944385793838021861581121654214674 rfl
  have hInt18 : (156595337366600354992064191615939887449 : Int) * 1099511627776 < ((902678532327 : Int)+1) * 190741651788465424026911453557313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147771707402671586005049872435659066575 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P07LogArgument / pow2z q11EdgeS000G005082P07LogK)) = N3.frac (902678532327) 1099511627776 := root129_rdn_cert (902678532327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P07LogDown = N3.frac (902678532327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902678532327 : Int) * 1099511627776 = (902678532327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P07LogArgument / pow2z q11EdgeS000G005082P07LogK)) = q11EdgeS000G005082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P07LogUp_exact : rup (q11EdgeS000G005082P07LogArgument / pow2z q11EdgeS000G005082P07LogK) = q11EdgeS000G005082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogArgument = N3.frac (156595337366600354992064191615939887449) (95370825894232712013455726778656640625) := rfl
  have hInt10 : (95370825894232712013455726778656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190741651788465424026911453557313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156595337366600354992064191615939887449 : Int) * 1 * (190741651788465424026911453557313281250 : Int) = (156595337366600354992064191615939887449 : Int) * 95370825894232712013455726778656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P07LogArgument / pow2z q11EdgeS000G005082P07LogK) = N3.frac (156595337366600354992064191615939887449) (190741651788465424026911453557313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (190741651788465424026911453557313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902678532328 : Int)-1) * 190741651788465424026911453557313281250 < (156595337366600354992064191615939887449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42969944385793838021861581121654214673 rfl
  have hInt18 : (156595337366600354992064191615939887449 : Int) * 1099511627776 ≤ (902678532328 : Int) * 190741651788465424026911453557313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147771707402671586005049872435659066576 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P07LogArgument / pow2z q11EdgeS000G005082P07LogK)) = N3.frac (902678532328) 1099511627776 := root129_rup_cert (902678532328 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P07LogUp = N3.frac (112834816541) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902678532328 : Int) * 137438953472 = (112834816541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P07LogArgument / pow2z q11EdgeS000G005082P07LogK)) = q11EdgeS000G005082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P07LogY_exact : logCoordinate q11EdgeS000G005082P07LogDown = q11EdgeS000G005082P07LogY := by
  have hBridge1 : q11EdgeS000G005082P07LogDown = N3.frac (902678532327) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902678532327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-196833095449 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P07LogDown - (1 : Rat)) = N3.frac (-196833095449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902678532327 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2002190160103 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P07LogDown + (1 : Rat)) = N3.frac (2002190160103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-196833095449 : Int) * 1099511627776 * (2002190160103 : Int) = (-196833095449 : Int) * 1099511627776 * (2002190160103 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P07LogDown - (1 : Rat)) / (q11EdgeS000G005082P07LogDown + (1 : Rat))) = N3.frac (-196833095449) (2002190160103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P07LogDown = ((q11EdgeS000G005082P07LogDown - (1 : Rat)) / (q11EdgeS000G005082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P07LogDown = N3.frac (-196833095449) (2002190160103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt23 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-196833095449 : Int) * 2002190160103 = (-196833095449 : Int) * 2002190160103 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P07LogDown = q11EdgeS000G005082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P07LogH0 : Rat := ((514118722531387440004462398279634878101279897322690306083175568018951459777538336853077196031870599702324325567485065189974516 : Rat) / 512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255)
def q11EdgeS000G005082P07LogH1 : Rat := ((42860284244013459332062213929719606308981675052466670758557970874025084337256258929503268489709542661 : Rat) / 127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695)
def q11EdgeS000G005082P07LogH2 : Rat := ((6422105839169311677361145650175625997252460894101469110430852626381472622496 : Rat) / 31888723508920888358038932287479636012842704803943828903684071896631860381855)
def q11EdgeS000G005082P07LogH3 : Rat := ((229000496286555358460394540504314003601051456599225 : Rat) / 1590949832728979654023398900063131246679307405257219)
def q11EdgeS000G005082P07LogH4 : Rat := ((44445109216522360803281108 : Rat) / 396867778284114400524090291)
def q11EdgeS000G005082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P07LogP1 : Rat := ((38743267464035144511601 : Rat) / 4008765437213276772970609)
def q11EdgeS000G005082P07LogP2 : Rat := ((1501040773789764217721699622836423672823583201 : Rat) / 16070200330595754081044433333971022693730377830881)
def q11EdgeS000G005082P07LogP3 : Rat := ((58155224173359109337576565589504259639609524059495171712233933214801 : Rat) / 64421663654385633046543297550463911137055969300896624047846609892185576529)
def q11EdgeS000G005082P07LogP4 : Rat := ((2253123404579374113337168121065955849419278109015507659461105132154192599034157432969406401 : Rat) / 258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161)
def q11EdgeS000G005082P07LogP5 : Rat := ((87293362693096158612370478556844157452721690713224032602857567091699785520074943157334908210554890747138028158001 : Rat) / 1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049)
def q11EdgeS000G005082P07LogP6 : Rat := ((3382030098653651701987894368334450910302276329286269864953462048507972534788102743012242467883600132319515533959506074567611130805469601 : Rat) / 4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841)
theorem q11EdgeS000G005082P07LogH6_exact : hsum (q11EdgeS000G005082P07LogY ^ 2) 6 0 = q11EdgeS000G005082P07LogH6 := by
  have hBridge1 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt2 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge6 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge8 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P07LogH5_exact : hsum (q11EdgeS000G005082P07LogY ^ 2) 5 1 = q11EdgeS000G005082P07LogH5 := by
  have hBridge1 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt2 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge6 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge8 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38743267464035144511601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4008765437213276772970609 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH6)) = q11EdgeS000G005082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 5 0 q11EdgeS000G005082P07LogH6 q11EdgeS000G005082P07LogH5 q11EdgeS000G005082P07LogH6_exact hBridge32
theorem q11EdgeS000G005082P07LogH4_exact : hsum (q11EdgeS000G005082P07LogY ^ 2) 4 2 = q11EdgeS000G005082P07LogH4 := by
  have hBridge1 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt2 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge6 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge8 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogH4 = N3.frac (44445109216522360803281108) (396867778284114400524090291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44096419809346044502676699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38743267464035144511601 : Int) * (1 : Int) * (44096419809346044502676699 : Int) = (38743267464035144511601 : Int) * 4008765437213276772970609 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH5) = N3.frac (38743267464035144511601) (44096419809346044502676699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44096419809346044502676699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396867778284114400524090291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44096419809346044502676699 + (38743267464035144511601 : Int) * 9) * (396867778284114400524090291 : Int) = (44445109216522360803281108 : Int) * 9 * 44096419809346044502676699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH5)) = N3.frac (44445109216522360803281108) (396867778284114400524090291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396867778284114400524090291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396867778284114400524090291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44445109216522360803281108 : Int) * 396867778284114400524090291 = (44445109216522360803281108 : Int) * 396867778284114400524090291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH5)) = q11EdgeS000G005082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 4 1 q11EdgeS000G005082P07LogH5 q11EdgeS000G005082P07LogH4 q11EdgeS000G005082P07LogH5_exact hBridge32
theorem q11EdgeS000G005082P07LogH3_exact : hsum (q11EdgeS000G005082P07LogY ^ 2) 3 3 = q11EdgeS000G005082P07LogH3 := by
  have hBridge1 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt2 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge6 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge8 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogH3 = N3.frac (229000496286555358460394540504314003601051456599225) (1590949832728979654023398900063131246679307405257219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P07LogH4 = N3.frac (44445109216522360803281108) (396867778284114400524090291) := rfl
  have hInt19 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396867778284114400524090291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1590949832728979654023398900063131246679307405257219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38743267464035144511601 : Int) * (44445109216522360803281108 : Int) * (1590949832728979654023398900063131246679307405257219 : Int) = (1721948753843979314194697638152396932578970133908 : Int) * 4008765437213276772970609 * 396867778284114400524090291 := rfl
  have hBridge23 : ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH4) = N3.frac (1721948753843979314194697638152396932578970133908) (1590949832728979654023398900063131246679307405257219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1590949832728979654023398900063131246679307405257219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1590949832728979654023398900063131246679307405257219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1590949832728979654023398900063131246679307405257219 + (1721948753843979314194697638152396932578970133908 : Int) * 7) * (1590949832728979654023398900063131246679307405257219 : Int) = (229000496286555358460394540504314003601051456599225 : Int) * 7 * 1590949832728979654023398900063131246679307405257219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH4)) = N3.frac (229000496286555358460394540504314003601051456599225) (1590949832728979654023398900063131246679307405257219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1590949832728979654023398900063131246679307405257219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1590949832728979654023398900063131246679307405257219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229000496286555358460394540504314003601051456599225 : Int) * 1590949832728979654023398900063131246679307405257219 = (229000496286555358460394540504314003601051456599225 : Int) * 1590949832728979654023398900063131246679307405257219 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH4)) = q11EdgeS000G005082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 3 2 q11EdgeS000G005082P07LogH4 q11EdgeS000G005082P07LogH3 q11EdgeS000G005082P07LogH4_exact hBridge32
theorem q11EdgeS000G005082P07LogH2_exact : hsum (q11EdgeS000G005082P07LogY ^ 2) 2 4 = q11EdgeS000G005082P07LogH2 := by
  have hBridge1 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt2 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge6 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge8 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogH2 = N3.frac (6422105839169311677361145650175625997252460894101469110430852626381472622496) (31888723508920888358038932287479636012842704803943828903684071896631860381855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P07LogH3 = N3.frac (229000496286555358460394540504314003601051456599225) (1590949832728979654023398900063131246679307405257219) := rfl
  have hInt19 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1590949832728979654023398900063131246679307405257219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6377744701784177671607786457495927202568540960788765780736814379326372076371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38743267464035144511601 : Int) * (229000496286555358460394540504314003601051456599225 : Int) * (6377744701784177671607786457495927202568540960788765780736814379326372076371 : Int) = (8872227477026801150671838535939758936783986662540665938807649411020109225 : Int) * 4008765437213276772970609 * 1590949832728979654023398900063131246679307405257219 := rfl
  have hBridge23 : ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH3) = N3.frac (8872227477026801150671838535939758936783986662540665938807649411020109225) (6377744701784177671607786457495927202568540960788765780736814379326372076371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6377744701784177671607786457495927202568540960788765780736814379326372076371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31888723508920888358038932287479636012842704803943828903684071896631860381855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6377744701784177671607786457495927202568540960788765780736814379326372076371 + (8872227477026801150671838535939758936783986662540665938807649411020109225 : Int) * 5) * (31888723508920888358038932287479636012842704803943828903684071896631860381855 : Int) = (6422105839169311677361145650175625997252460894101469110430852626381472622496 : Int) * 5 * 6377744701784177671607786457495927202568540960788765780736814379326372076371 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH3)) = N3.frac (6422105839169311677361145650175625997252460894101469110430852626381472622496) (31888723508920888358038932287479636012842704803943828903684071896631860381855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31888723508920888358038932287479636012842704803943828903684071896631860381855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31888723508920888358038932287479636012842704803943828903684071896631860381855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6422105839169311677361145650175625997252460894101469110430852626381472622496 : Int) * 31888723508920888358038932287479636012842704803943828903684071896631860381855 = (6422105839169311677361145650175625997252460894101469110430852626381472622496 : Int) * 31888723508920888358038932287479636012842704803943828903684071896631860381855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH3)) = q11EdgeS000G005082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 2 3 q11EdgeS000G005082P07LogH3 q11EdgeS000G005082P07LogH2 q11EdgeS000G005082P07LogH3_exact hBridge32
theorem q11EdgeS000G005082P07LogH1_exact : hsum (q11EdgeS000G005082P07LogY ^ 2) 1 5 = q11EdgeS000G005082P07LogH1 := by
  have hBridge1 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt2 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge6 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge8 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogH1 = N3.frac (42860284244013459332062213929719606308981675052466670758557970874025084337256258929503268489709542661) (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P07LogH2 = N3.frac (6422105839169311677361145650175625997252460894101469110430852626381472622496) (31888723508920888358038932287479636012842704803943828903684071896631860381855) := rfl
  have hInt19 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31888723508920888358038932287479636012842704803943828903684071896631860381855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38743267464035144511601 : Int) * (6422105839169311677361145650175625997252460894101469110430852626381472622496 : Int) * (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 : Int) = (248813364209278511669948875360662660137553069527921674006775223495086936557792216253376774565576096 : Int) * 4008765437213276772970609 * 31888723508920888358038932287479636012842704803943828903684071896631860381855 := rfl
  have hBridge23 : ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH2) = N3.frac (248813364209278511669948875360662660137553069527921674006775223495086936557792216253376774565576096) (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 + (248813364209278511669948875360662660137553069527921674006775223495086936557792216253376774565576096 : Int) * 3) * (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 : Int) = (42860284244013459332062213929719606308981675052466670758557970874025084337256258929503268489709542661 : Int) * 3 * 127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH2)) = N3.frac (42860284244013459332062213929719606308981675052466670758557970874025084337256258929503268489709542661) (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42860284244013459332062213929719606308981675052466670758557970874025084337256258929503268489709542661 : Int) * 127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 = (42860284244013459332062213929719606308981675052466670758557970874025084337256258929503268489709542661 : Int) * 127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH2)) = q11EdgeS000G005082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 1 4 q11EdgeS000G005082P07LogH2 q11EdgeS000G005082P07LogH1 q11EdgeS000G005082P07LogH2_exact hBridge32
theorem q11EdgeS000G005082P07LogH0_exact : hsum (q11EdgeS000G005082P07LogY ^ 2) 0 6 = q11EdgeS000G005082P07LogH0 := by
  have hBridge1 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt2 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge6 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge8 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P07LogH0 = N3.frac (514118722531387440004462398279634878101279897322690306083175568018951459777538336853077196031870599702324325567485065189974516) (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P07LogH1 = N3.frac (42860284244013459332062213929719606308981675052466670758557970874025084337256258929503268489709542661) (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695) := rfl
  have hInt19 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38743267464035144511601 : Int) * (42860284244013459332062213929719606308981675052466670758557970874025084337256258929503268489709542661 : Int) * (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 : Int) = (1660547456050384799474809033503409007942365636535055617413817059715615680800889614299839157747477930448845296475169918910261 : Int) * 4008765437213276772970609 * 127834412639412542461176795163076830946532365948816247253653586951589992202095400139749675145431899695 := rfl
  have hBridge23 : ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH1) = N3.frac (1660547456050384799474809033503409007942365636535055617413817059715615680800889614299839157747477930448845296475169918910261) (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 + (1660547456050384799474809033503409007942365636535055617413817059715615680800889614299839157747477930448845296475169918910261 : Int) * 1) * (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 : Int) = (514118722531387440004462398279634878101279897322690306083175568018951459777538336853077196031870599702324325567485065189974516 : Int) * 1 * 512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH1)) = N3.frac (514118722531387440004462398279634878101279897322690306083175568018951459777538336853077196031870599702324325567485065189974516) (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (514118722531387440004462398279634878101279897322690306083175568018951459777538336853077196031870599702324325567485065189974516 : Int) * 512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 = (514118722531387440004462398279634878101279897322690306083175568018951459777538336853077196031870599702324325567485065189974516 : Int) * 512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P07LogY ^ 2) * q11EdgeS000G005082P07LogH1)) = q11EdgeS000G005082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 0 5 q11EdgeS000G005082P07LogH1 q11EdgeS000G005082P07LogH0 q11EdgeS000G005082P07LogH1_exact hBridge32
theorem q11EdgeS000G005082P07LogP0_exact : (q11EdgeS000G005082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P07LogP0 := by
  have hBridge1 : q11EdgeS000G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P07LogP1_exact : (q11EdgeS000G005082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P07LogP1 := by
  have hBridge1 : q11EdgeS000G005082P07LogP1 = N3.frac (38743267464035144511601) (4008765437213276772970609) := rfl
  have hBridge2 : q11EdgeS000G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt4 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge8 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge10 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38743267464035144511601 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 1 * 4008765437213276772970609 := rfl
  have hBridge15 : (q11EdgeS000G005082P07LogP0 * (q11EdgeS000G005082P07LogY ^ 2)) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38743267464035144511601 : Int) * 4008765437213276772970609 = (38743267464035144511601 : Int) * 4008765437213276772970609 := rfl
  have hBridge19 : (q11EdgeS000G005082P07LogP0 * (q11EdgeS000G005082P07LogY ^ 2)) = q11EdgeS000G005082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 0 q11EdgeS000G005082P07LogP0 q11EdgeS000G005082P07LogP1 q11EdgeS000G005082P07LogP0_exact hBridge19
theorem q11EdgeS000G005082P07LogP2_exact : (q11EdgeS000G005082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P07LogP2 := by
  have hBridge1 : q11EdgeS000G005082P07LogP2 = N3.frac (1501040773789764217721699622836423672823583201) (16070200330595754081044433333971022693730377830881) := rfl
  have hBridge2 : q11EdgeS000G005082P07LogP1 = N3.frac (38743267464035144511601) (4008765437213276772970609) := rfl
  have hBridge3 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt4 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge8 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge10 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge9.trans hBridge8
  have hInt11 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16070200330595754081044433333971022693730377830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38743267464035144511601 : Int) * (38743267464035144511601 : Int) * (16070200330595754081044433333971022693730377830881 : Int) = (1501040773789764217721699622836423672823583201 : Int) * 4008765437213276772970609 * 4008765437213276772970609 := rfl
  have hBridge15 : (q11EdgeS000G005082P07LogP1 * (q11EdgeS000G005082P07LogY ^ 2)) = N3.frac (1501040773789764217721699622836423672823583201) (16070200330595754081044433333971022693730377830881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16070200330595754081044433333971022693730377830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16070200330595754081044433333971022693730377830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1501040773789764217721699622836423672823583201 : Int) * 16070200330595754081044433333971022693730377830881 = (1501040773789764217721699622836423672823583201 : Int) * 16070200330595754081044433333971022693730377830881 := rfl
  have hBridge19 : (q11EdgeS000G005082P07LogP1 * (q11EdgeS000G005082P07LogY ^ 2)) = q11EdgeS000G005082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 1 q11EdgeS000G005082P07LogP1 q11EdgeS000G005082P07LogP2 q11EdgeS000G005082P07LogP1_exact hBridge19
theorem q11EdgeS000G005082P07LogP3_exact : (q11EdgeS000G005082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P07LogP3 := by
  have hBridge1 : q11EdgeS000G005082P07LogP3 = N3.frac (58155224173359109337576565589504259639609524059495171712233933214801) (64421663654385633046543297550463911137055969300896624047846609892185576529) := rfl
  have hBridge2 : q11EdgeS000G005082P07LogP2 = N3.frac (1501040773789764217721699622836423672823583201) (16070200330595754081044433333971022693730377830881) := rfl
  have hBridge3 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt4 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge8 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge10 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge9.trans hBridge8
  have hInt11 : (16070200330595754081044433333971022693730377830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64421663654385633046543297550463911137055969300896624047846609892185576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1501040773789764217721699622836423672823583201 : Int) * (38743267464035144511601 : Int) * (64421663654385633046543297550463911137055969300896624047846609892185576529 : Int) = (58155224173359109337576565589504259639609524059495171712233933214801 : Int) * 16070200330595754081044433333971022693730377830881 * 4008765437213276772970609 := rfl
  have hBridge15 : (q11EdgeS000G005082P07LogP2 * (q11EdgeS000G005082P07LogY ^ 2)) = N3.frac (58155224173359109337576565589504259639609524059495171712233933214801) (64421663654385633046543297550463911137055969300896624047846609892185576529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64421663654385633046543297550463911137055969300896624047846609892185576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64421663654385633046543297550463911137055969300896624047846609892185576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58155224173359109337576565589504259639609524059495171712233933214801 : Int) * 64421663654385633046543297550463911137055969300896624047846609892185576529 = (58155224173359109337576565589504259639609524059495171712233933214801 : Int) * 64421663654385633046543297550463911137055969300896624047846609892185576529 := rfl
  have hBridge19 : (q11EdgeS000G005082P07LogP2 * (q11EdgeS000G005082P07LogY ^ 2)) = q11EdgeS000G005082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 2 q11EdgeS000G005082P07LogP2 q11EdgeS000G005082P07LogP3 q11EdgeS000G005082P07LogP2_exact hBridge19
theorem q11EdgeS000G005082P07LogP4_exact : (q11EdgeS000G005082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P07LogP4 := by
  have hBridge1 : q11EdgeS000G005082P07LogP4 = N3.frac (2253123404579374113337168121065955849419278109015507659461105132154192599034157432969406401) (258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161) := rfl
  have hBridge2 : q11EdgeS000G005082P07LogP3 = N3.frac (58155224173359109337576565589504259639609524059495171712233933214801) (64421663654385633046543297550463911137055969300896624047846609892185576529) := rfl
  have hBridge3 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt4 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge8 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge10 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge9.trans hBridge8
  have hInt11 : (64421663654385633046543297550463911137055969300896624047846609892185576529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58155224173359109337576565589504259639609524059495171712233933214801 : Int) * (38743267464035144511601 : Int) * (258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161 : Int) = (2253123404579374113337168121065955849419278109015507659461105132154192599034157432969406401 : Int) * 64421663654385633046543297550463911137055969300896624047846609892185576529 * 4008765437213276772970609 := rfl
  have hBridge15 : (q11EdgeS000G005082P07LogP3 * (q11EdgeS000G005082P07LogY ^ 2)) = N3.frac (2253123404579374113337168121065955849419278109015507659461105132154192599034157432969406401) (258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2253123404579374113337168121065955849419278109015507659461105132154192599034157432969406401 : Int) * 258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161 = (2253123404579374113337168121065955849419278109015507659461105132154192599034157432969406401 : Int) * 258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161 := rfl
  have hBridge19 : (q11EdgeS000G005082P07LogP3 * (q11EdgeS000G005082P07LogY ^ 2)) = q11EdgeS000G005082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 3 q11EdgeS000G005082P07LogP3 q11EdgeS000G005082P07LogP4 q11EdgeS000G005082P07LogP3_exact hBridge19
theorem q11EdgeS000G005082P07LogP5_exact : (q11EdgeS000G005082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P07LogP5 := by
  have hBridge1 : q11EdgeS000G005082P07LogP5 = N3.frac (87293362693096158612370478556844157452721690713224032602857567091699785520074943157334908210554890747138028158001) (1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049) := rfl
  have hBridge2 : q11EdgeS000G005082P07LogP4 = N3.frac (2253123404579374113337168121065955849419278109015507659461105132154192599034157432969406401) (258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161) := rfl
  have hBridge3 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt4 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge8 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge10 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge9.trans hBridge8
  have hInt11 : (258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2253123404579374113337168121065955849419278109015507659461105132154192599034157432969406401 : Int) * (38743267464035144511601 : Int) * (1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049 : Int) = (87293362693096158612370478556844157452721690713224032602857567091699785520074943157334908210554890747138028158001 : Int) * 258251338665479883759953121541569355447540133229931812633643610003212105458778586140908434637236161 * 4008765437213276772970609 := rfl
  have hBridge15 : (q11EdgeS000G005082P07LogP4 * (q11EdgeS000G005082P07LogY ^ 2)) = N3.frac (87293362693096158612370478556844157452721690713224032602857567091699785520074943157334908210554890747138028158001) (1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87293362693096158612370478556844157452721690713224032602857567091699785520074943157334908210554890747138028158001 : Int) * 1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049 = (87293362693096158612370478556844157452721690713224032602857567091699785520074943157334908210554890747138028158001 : Int) * 1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049 := rfl
  have hBridge19 : (q11EdgeS000G005082P07LogP4 * (q11EdgeS000G005082P07LogY ^ 2)) = q11EdgeS000G005082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 4 q11EdgeS000G005082P07LogP4 q11EdgeS000G005082P07LogP5 q11EdgeS000G005082P07LogP4_exact hBridge19
theorem q11EdgeS000G005082P07LogP6_exact : (q11EdgeS000G005082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P07LogP6 := by
  have hBridge1 : q11EdgeS000G005082P07LogP6 = N3.frac (3382030098653651701987894368334450910302276329286269864953462048507972534788102743012242467883600132319515533959506074567611130805469601) (4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841) := rfl
  have hBridge2 : q11EdgeS000G005082P07LogP5 = N3.frac (87293362693096158612370478556844157452721690713224032602857567091699785520074943157334908210554890747138028158001) (1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049) := rfl
  have hBridge3 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hInt4 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge8 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge10 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge9.trans hBridge8
  have hInt11 : (1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87293362693096158612370478556844157452721690713224032602857567091699785520074943157334908210554890747138028158001 : Int) * (38743267464035144511601 : Int) * (4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841 : Int) = (3382030098653651701987894368334450910302276329286269864953462048507972534788102743012242467883600132319515533959506074567611130805469601 : Int) * 1035269040556236475161591089386124179986540468052838889829821719109567361811590802502580518937622468226011071254565444992049 * 4008765437213276772970609 := rfl
  have hBridge15 : (q11EdgeS000G005082P07LogP5 * (q11EdgeS000G005082P07LogY ^ 2)) = N3.frac (3382030098653651701987894368334450910302276329286269864953462048507972534788102743012242467883600132319515533959506074567611130805469601) (4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3382030098653651701987894368334450910302276329286269864953462048507972534788102743012242467883600132319515533959506074567611130805469601 : Int) * 4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841 = (3382030098653651701987894368334450910302276329286269864953462048507972534788102743012242467883600132319515533959506074567611130805469601 : Int) * 4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841 := rfl
  have hBridge19 : (q11EdgeS000G005082P07LogP5 * (q11EdgeS000G005082P07LogY ^ 2)) = q11EdgeS000G005082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07LogY ^ 2) 5 q11EdgeS000G005082P07LogP5 q11EdgeS000G005082P07LogP6 q11EdgeS000G005082P07LogP5_exact hBridge19
def q11EdgeS000G005082P07LogPositive : QI := ⟨((136309833509 : Rat) / 274877906944), ((545239334039 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P07LogPositive_exact : logPos q11EdgeS000G005082P07LogArgument q11EdgeS000G005082P07LogK = q11EdgeS000G005082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P07LogArgument q11EdgeS000G005082P07LogK q11EdgeS000G005082P07LogDown q11EdgeS000G005082P07LogUp q11EdgeS000G005082P07LogY q11EdgeS000G005082P07LogH0 q11EdgeS000G005082P07LogP6 q11EdgeS000G005082P07LogPositive
    q11EdgeS000G005082P07LogDown_exact q11EdgeS000G005082P07LogUp_exact q11EdgeS000G005082P07LogY_exact q11EdgeS000G005082P07LogH0_exact q11EdgeS000G005082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P07LogDown = N3.frac (902678532327) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P07LogUp = N3.frac (112834816541) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G005082P07LogY = N3.frac (-196833095449) (2002190160103) := rfl
  have hBridge7 : q11EdgeS000G005082P07LogH0 = N3.frac (514118722531387440004462398279634878101279897322690306083175568018951459777538336853077196031870599702324325567485065189974516) (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255) := rfl
  have hBridge8 : q11EdgeS000G005082P07LogP6 = N3.frac (3382030098653651701987894368334450910302276329286269864953462048507972534788102743012242467883600132319515533959506074567611130805469601) (4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902678532327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902678532326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2002190160103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002190160102 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-196833095449 : Int) * 1 < (0 : Int) * 2002190160103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196833095448 rfl
  have hBridge16 : q11EdgeS000G005082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082P07LogY) = N3.frac (196833095449) (2002190160103) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-196833095449) (2002190160103))
  have hInt18 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-196833095449 : Int) * (514118722531387440004462398279634878101279897322690306083175568018951459777538336853077196031870599702324325567485065189974516 : Int) * (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 : Int) = (-101195579584138530876798108226506825354178705918782020570736721912899064523290087764058458015906469797224474961579338927420241225705577684 : Int) * 2002190160103 * 512458175075337055204987589246131469093337531686155250465761750959235844096737447238777356874123121771875480271009895271064255 := rfl
  have hBridge22 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0) = N3.frac (-101195579584138530876798108226506825354178705918782020570736721912899064523290087764058458015906469797224474961579338927420241225705577684) (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-101195579584138530876798108226506825354178705918782020570736721912899064523290087764058458015906469797224474961579338927420241225705577684 : Int) * (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 : Int) = (-202391159168277061753596216453013650708357411837564041141473443825798129046580175528116916031812939594448949923158677854840482451411155368 : Int) * 1 * 1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) = N3.frac (-202391159168277061753596216453013650708357411837564041141473443825798129046580175528116916031812939594448949923158677854840482451411155368) (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8309390990587284311975482133501218562511193991824769150803757992718846134385834923896101193173211704397309657090935670531647318643590581132878209200445760407623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196833095449 : Int) * (3382030098653651701987894368334450910302276329286269864953462048507972534788102743012242467883600132319515533959506074567611130805469601 : Int) * (8309390990587284311975482133501218562511193991824769150803757992718846134385834923896101193173211704397309657090935670531647318643590581132878209200445760407623 : Int) = (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849 : Int) * 2002190160103 * 4150150747998790876552707997134642614968363345908676189965474780453621963659591585266388113649891141554392051108089198314466859240383288384115687841 := rfl
  have hBridge32 : ((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) = N3.frac (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849) (8309390990587284311975482133501218562511193991824769150803757992718846134385834923896101193173211704397309657090935670531647318643590581132878209200445760407623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2002190160103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-196833095449 : Int) * (-196833095449 : Int) * (4008765437213276772970609 : Int) = (38743267464035144511601 : Int) * 2002190160103 * 2002190160103 := rfl
  have hBridge37 : (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) = N3.frac (38743267464035144511601) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082P07LogY ^ 2) = (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogY) := pow_two q11EdgeS000G005082P07LogY
  have hBridge39 : (q11EdgeS000G005082P07LogY ^ 2) = N3.frac (38743267464035144511601) (4008765437213276772970609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4008765437213276772970609 - (38743267464035144511601 : Int) * 1) * (4008765437213276772970609 : Int) = (3970022169749241628459008 : Int) * 1 * 4008765437213276772970609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2)) = N3.frac (3970022169749241628459008) (4008765437213276772970609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8309390990587284311975482133501218562511193991824769150803757992718846134385834923896101193173211704397309657090935670531647318643590581132878209200445760407623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4008765437213276772970609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8229083733239904767770143804644970294771894262495429791625738069278721897145808345278613131152344411791440341507410645444231885361346538162528576815017152741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3970022169749241628459008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849 : Int) * 4008765437213276772970609 * (8229083733239904767770143804644970294771894262495429791625738069278721897145808345278613131152344411791440341507410645444231885361346538162528576815017152741376 : Int) = (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849 : Int) * 8309390990587284311975482133501218562511193991824769150803757992718846134385834923896101193173211704397309657090935670531647318643590581132878209200445760407623 * (3970022169749241628459008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))) = N3.frac (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849) (8229083733239904767770143804644970294771894262495429791625738069278721897145808345278613131152344411791440341507410645444231885361346538162528576815017152741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8229083733239904767770143804644970294771894262495429791625738069278721897145808345278613131152344411791440341507410645444231885361346538162528576815017152741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849 : Int) * (4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688 : Int) = (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849 : Int) * 1 * 8229083733239904767770143804644970294771894262495429791625738069278721897145808345278613131152344411791440341507410645444231885361346538162528576815017152741376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2)))) = N3.frac (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849) (4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G005082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G005082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G005082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((112834816541 : Int) * 1099511627776 - (902678532327 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G005082P07LogUp - q11EdgeS000G005082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902678532327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902678532327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902678532327 : Int) = (1 : Int) * 1099511627776 * (902678532327 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082P07LogUp - q11EdgeS000G005082P07LogDown) / q11EdgeS000G005082P07LogDown) = N3.frac (1) (902678532327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1870246303009069265402305410146584157902703241476234043551304106654254976624047351199684802534623729952600077615320601237325428491215122309665585639776625623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-202391159168277061753596216453013650708357411837564041141473443825798129046580175528116916031812939594448949923158677854840482451411155368 : Int) * 4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688 - (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849 : Int) * 1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265) * (1870246303009069265402305410146584157902703241476234043551304106654254976624047351199684802534623729952600077615320601237325428491215122309665585639776625623040 : Int) = (-368915238227716463211934194648554411603849843594582611611333812616298303381406203273672565914617322574337381048163320770287172800206933239596560445519395153143 : Int) * 1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 * 4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) = N3.frac (-368915238227716463211934194648554411603849843594582611611333812616298303381406203273672565914617322574337381048163320770287172800206933239596560445519395153143) (1870246303009069265402305410146584157902703241476234043551304106654254976624047351199684802534623729952600077615320601237325428491215122309665585639776625623040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1870246303009069265402305410146584157902703241476234043551304106654254976624047351199684802534623729952600077615320601237325428491215122309665585639776625623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (178360586453349043407660046591432967939634632251380352358942423501420495664982543106049041989767430300960548173458156703693907593842994910208281101205504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-368915238227716463211934194648554411603849843594582611611333812616298303381406203273672565914617322574337381048163320770287172800206933239596560445519395153143 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1870246303009069265402305410146584157902703241476234043551304106654254976624047351199684802534623729952600077615320601237325428491215122309665585639776625623040) * (178360586453349043407660046591432967939634632251380352358942423501420495664982543106049041989767430300960548173458156703693907593842994910208281101205504000000000000000000000 : Int) = (88447638860290628180576228510491617197870805762671242239512305603195362108316203109953200149677347289229519533410699842189633203531183592676046954320475079368987423368196793 : Int) * 1870246303009069265402305410146584157902703241476234043551304106654254976624047351199684802534623729952600077615320601237325428491215122309665585639776625623040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) + ((q11EdgeS000G005082P07LogK : Rat) * L2.lo)) = N3.frac (88447638860290628180576228510491617197870805762671242239512305603195362108316203109953200149677347289229519533410699842189633203531183592676046954320475079368987423368196793) (178360586453349043407660046591432967939634632251380352358942423501420495664982543106049041989767430300960548173458156703693907593842994910208281101205504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6857569777699920639808453170537475245643245218746191493021448391065601580954840287732177609293620343159533617922842204536859904467788781802107147345847627284480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-202391159168277061753596216453013650708357411837564041141473443825798129046580175528116916031812939594448949923158677854840482451411155368 : Int) * 4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688 + (665695453219685111849784515244904539182532894164377710373557135336968825977417100204947439456463981866596230861289660076261913113747822224900945849 : Int) * 1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265) * (6857569777699920639808453170537475245643245218746191493021448391065601580954840287732177609293620343159533617922842204536859904467788781802107147345847627284480 : Int) = (-1352689206832741380266359763338533560829966411382861132927676053891848588614032849250208018019580357974382183903710188721515334733837882168141562226154779075361 : Int) * 1026038715600180302647562650796839967177376068817322016478557585472926028518583096906963151429771740798165532886393320042269403301650418265 * 4114541866619952383885071902322485147385947131247714895812869034639360948572904172639306565576172205895720170753705322722115942680673269081264288407508576370688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) = N3.frac (-1352689206832741380266359763338533560829966411382861132927676053891848588614032849250208018019580357974382183903710188721515334733837882168141562226154779075361) (6857569777699920639808453170537475245643245218746191493021448391065601580954840287732177609293620343159533617922842204536859904467788781802107147345847627284480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6857569777699920639808453170537475245643245218746191493021448391065601580954840287732177609293620343159533617922842204536859904467788781802107147345847627284480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902678532327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20572709333099761919425359511612425736929735656238574479064345173196804742864520863196532827880861029478600853768526613610579713403366345406321442037542881853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1352689206832741380266359763338533560829966411382861132927676053891848588614032849250208018019580357974382183903710188721515334733837882168141562226154779075361 : Int) * 902678532327 + (1 : Int) * 6857569777699920639808453170537475245643245218746191493021448391065601580954840287732177609293620343159533617922842204536859904467788781802107147345847627284480) * (20572709333099761919425359511612425736929735656238574479064345173196804742864520863196532827880861029478600853768526613610579713403366345406321442037542881853440 : Int) = (-4058067620475433403458660086594123633346130042718519334670990959139717451777373514449733017720452302095724347499552462436493139979262160509488971928285319211363 : Int) * 6857569777699920639808453170537475245643245218746191493021448391065601580954840287732177609293620343159533617922842204536859904467788781802107147345847627284480 * 902678532327 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) + ((q11EdgeS000G005082P07LogUp - q11EdgeS000G005082P07LogDown) / q11EdgeS000G005082P07LogDown)) = N3.frac (-4058067620475433403458660086594123633346130042718519334670990959139717451777373514449733017720452302095724347499552462436493139979262160509488971928285319211363) (20572709333099761919425359511612425736929735656238574479064345173196804742864520863196532827880861029478600853768526613610579713403366345406321442037542881853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20572709333099761919425359511612425736929735656238574479064345173196804742864520863196532827880861029478600853768526613610579713403366345406321442037542881853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1961966450986839477484260512505762647335980954765183875948366658515625452314807974166539461887441733310566029908039723740632983532272944012291092113260544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4058067620475433403458660086594123633346130042718519334670990959139717451777373514449733017720452302095724347499552462436493139979262160509488971928285319211363 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 20572709333099761919425359511612425736929735656238574479064345173196804742864520863196532827880861029478600853768526613610579713403366345406321442037542881853440) * (1961966450986839477484260512505762647335980954765183875948366658515625452314807974166539461887441733310566029908039723740632983532272944012291092113260544000000000000000000000 : Int) = (972924027466005260729936380043122581067261426821457431227673035136717058361724269473868709573697177821331784346327524835182801488841363153058092109195852877550316872698581517 : Int) * 20572709333099761919425359511612425736929735656238574479064345173196804742864520863196532827880861029478600853768526613610579713403366345406321442037542881853440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) + ((q11EdgeS000G005082P07LogUp - q11EdgeS000G005082P07LogDown) / q11EdgeS000G005082P07LogDown)) + ((q11EdgeS000G005082P07LogK : Rat) * L2.hi)) = N3.frac (972924027466005260729936380043122581067261426821457431227673035136717058361724269473868709573697177821331784346327524835182801488841363153058092109195852877550316872698581517) (1961966450986839477484260512505762647335980954765183875948366658515625452314807974166539461887441733310566029908039723740632983532272944012291092113260544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (178360586453349043407660046591432967939634632251380352358942423501420495664982543106049041989767430300960548173458156703693907593842994910208281101205504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545239334036 : Int) * 178360586453349043407660046591432967939634632251380352358942423501420495664982543106049041989767430300960548173458156703693907593842994910208281101205504000000000000000000000 ≤ (88447638860290628180576228510491617197870805762671242239512305603195362108316203109953200149677347289229519533410699842189633203531183592676046954320475079368987423368196793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127506429812726410623934696892279587558988030785394178969711782272392939232634026095472935355633757844965028387074766029471464373443332916338952744904012800438116461332922368 rfl
  have hInt115 : (88447638860290628180576228510491617197870805762671242239512305603195362108316203109953200149677347289229519533410699842189633203531183592676046954320475079368987423368196793 : Int) * 1099511627776 < ((545239334036 : Int)+1) * 178360586453349043407660046591432967939634632251380352358942423501420495664982543106049041989767430300960548173458156703693907593842994910208281101205504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50854156640622632783725349699153380380646601465986173389230641229027556432348517010576106634133672455995519786383390674222443220399661993869328356301491199561883538667077631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) + ((q11EdgeS000G005082P07LogK : Rat) * L2.lo))) = N3.frac (545239334036) 1099511627776 := root129_rdn_cert (545239334036 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1961966450986839477484260512505762647335980954765183875948366658515625452314807974166539461887441733310566029908039723740632983532272944012291092113260544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545239334039 : Int)-1) * 1961966450986839477484260512505762647335980954765183875948366658515625452314807974166539461887441733310566029908039723740632983532272944012291092113260544000000000000000000000 < (972924027466005260729936380043122581067261426821457431227673035136717058361724269473868709573697177821331784346327524835182801488841363153058092109195852877550316872698581517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566452123425541688592073712401020135376706743127310356971232306877417982881967656932765835048412326912003604772681997802322626950395936836980256442365840045415137562897416191 rfl
  have hInt119 : (972924027466005260729936380043122581067261426821457431227673035136717058361724269473868709573697177821331784346327524835182801488841363153058092109195852877550316872698581517 : Int) * 1099511627776 ≤ (545239334039 : Int) * 1961966450986839477484260512505762647335980954765183875948366658515625452314807974166539461887441733310566029908039723740632983532272944012291092113260544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1395514327561297788892186800104742511959274211637873518977134351638207469432840317233773626839029406398562425135357725938310356581877007175310835670894703954584862437102583808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) + ((q11EdgeS000G005082P07LogUp - q11EdgeS000G005082P07LogDown) / q11EdgeS000G005082P07LogDown)) + ((q11EdgeS000G005082P07LogK : Rat) * L2.hi))) = N3.frac (545239334039) 1099511627776 := root129_rup_cert (545239334039 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082P07LogPositive.lo = N3.frac (136309833509) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G005082P07LogPositive.hi = N3.frac (545239334039) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545239334036 : Int) * 274877906944 = (136309833509 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) + ((q11EdgeS000G005082P07LogK : Rat) * L2.lo))) = q11EdgeS000G005082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545239334039 : Int) * 1099511627776 = (545239334039 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082P07LogY * q11EdgeS000G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P07LogY) * q11EdgeS000G005082P07LogP6) / ((1 : Rat) - (q11EdgeS000G005082P07LogY ^ 2))))) + ((q11EdgeS000G005082P07LogUp - q11EdgeS000G005082P07LogDown) / q11EdgeS000G005082P07LogDown)) + ((q11EdgeS000G005082P07LogK : Rat) * L2.hi))) = q11EdgeS000G005082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082P07LogValue : QI := ⟨((136309833509 : Rat) / 274877906944), ((545239334039 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P07LogValue_exact : logI q11EdgeS000G005082P07LogArgument = q11EdgeS000G005082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P07LogArgument q11EdgeS000G005082P07LogK q11EdgeS000G005082P07LogPositive q11EdgeS000G005082P07LogValue q11EdgeS000G005082P07LogK_exact q11EdgeS000G005082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P07LogArgument = N3.frac (156595337366600354992064191615939887449) (95370825894232712013455726778656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (95370825894232712013455726778656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95370825894232712013455726778656640624 rfl
  have hInt7 : (0 : Int) * 95370825894232712013455726778656640625 < (156595337366600354992064191615939887449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156595337366600354992064191615939887448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P07LogPositive.lo = N3.frac (136309833509) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G005082P07LogPositive.hi = N3.frac (545239334039) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082P07LogValue.lo = N3.frac (136309833509) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G005082P07LogValue.hi = N3.frac (545239334039) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136309833509 : Int) * 274877906944 = (136309833509 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G005082P07LogPositive.lo = q11EdgeS000G005082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545239334039 : Int) * 1099511627776 = (545239334039 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082P07LogPositive.hi = q11EdgeS000G005082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P07AtanMagnitude : Rat := ((291010471286957201 : Rat) / 2193927343750000)
def q11EdgeS000G005082P07AtanReduced : Rat := ((2193927343750000 : Rat) / 291010471286957201)
def q11EdgeS000G005082P07AtanRatio : Rat := ((2193927343750000 : Rat) / 291010471286957201)
def q11EdgeS000G005082P07AtanDown : Rat := ((8289215897 : Rat) / 1099511627776)
def q11EdgeS000G005082P07AtanUp : Rat := ((4144607949 : Rat) / 549755813888)
def q11EdgeS000G005082P07AtanIndex : Nat := 0
theorem q11EdgeS000G005082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P07AtanArgument = q11EdgeS000G005082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P07AtanArgument = N3.frac (291010471286957201) (2193927343750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2193927343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193927343749999 rfl
  have hInt5 : (0 : Int) * 2193927343750000 ≤ (291010471286957201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291010471286957201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P07AtanMagnitude = N3.frac (291010471286957201) (2193927343750000) := rfl
  have hInt8 : (2193927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2193927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (291010471286957201 : Int) * 2193927343750000 = (291010471286957201 : Int) * 2193927343750000 := rfl
  have hBridge11 : q11EdgeS000G005082P07AtanArgument = q11EdgeS000G005082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P07AtanMagnitude = q11EdgeS000G005082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P07AtanMagnitude = N3.frac (291010471286957201) (2193927343750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2193927343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193927343749999 rfl
  have hInt5 : (1 : Int) * 2193927343750000 < (291010471286957201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288816543943207200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2193927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2193927343750000 * (291010471286957201 : Int) = (2193927343750000 : Int) * 1 * (291010471286957201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P07AtanMagnitude) = N3.frac (2193927343750000) (291010471286957201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P07AtanReduced = N3.frac (2193927343750000) (291010471286957201) := rfl
  have hInt14 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2193927343750000 : Int) * 291010471286957201 = (2193927343750000 : Int) * 291010471286957201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P07AtanMagnitude) = q11EdgeS000G005082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P07AtanIndex_exact : atIdx q11EdgeS000G005082P07AtanReduced = q11EdgeS000G005082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P07AtanReduced = N3.frac (2193927343750000) (291010471286957201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (291010471286957201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291010471286957200 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2193927343750000 : Int) * 8 < (1 : Int) * 291010471286957201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273459052536957200 rfl
  have hBridge13 : q11EdgeS000G005082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P07AtanIndex]
theorem q11EdgeS000G005082P07AtanRatio_exact : (q11EdgeS000G005082P07AtanReduced - (q11EdgeS000G005082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P07AtanReduced * ((q11EdgeS000G005082P07AtanIndex : Rat) / 4)) = q11EdgeS000G005082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P07AtanReduced = N3.frac (2193927343750000) (291010471286957201) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2193927343750000 : Int) * 1 - (0 : Int) * 291010471286957201) * (291010471286957201 : Int) = (2193927343750000 : Int) * 291010471286957201 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P07AtanReduced - ((q11EdgeS000G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2193927343750000) (291010471286957201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2193927343750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 291010471286957201 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P07AtanReduced * ((q11EdgeS000G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P07AtanReduced * ((q11EdgeS000G005082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2193927343750000 : Int) * 1 * (291010471286957201 : Int) = (2193927343750000 : Int) * 291010471286957201 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P07AtanReduced - ((q11EdgeS000G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P07AtanReduced * ((q11EdgeS000G005082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2193927343750000) (291010471286957201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P07AtanRatio = N3.frac (2193927343750000) (291010471286957201) := rfl
  have hInt35 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (291010471286957201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2193927343750000 : Int) * 291010471286957201 = (2193927343750000 : Int) * 291010471286957201 := rfl
  have hBridge38 : ((q11EdgeS000G005082P07AtanReduced - ((q11EdgeS000G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P07AtanReduced * ((q11EdgeS000G005082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P07AtanDown_exact : rdn q11EdgeS000G005082P07AtanRatio = q11EdgeS000G005082P07AtanDown := by
  have hBridge1 : q11EdgeS000G005082P07AtanRatio = N3.frac (2193927343750000) (291010471286957201) := rfl
  have hInt2 : 0 < (291010471286957201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8289215897 : Int) * 291010471286957201 ≤ (2193927343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163530720712175703 rfl
  have hInt4 : (2193927343750000 : Int) * 1099511627776 < ((8289215897 : Int)+1) * 291010471286957201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127479750574781497 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P07AtanRatio) = N3.frac (8289215897) 1099511627776 := root129_rdn_cert (8289215897 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8289215897 : Int) * 1099511627776 = (8289215897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P07AtanRatio) = q11EdgeS000G005082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P07AtanUp_exact : rup q11EdgeS000G005082P07AtanRatio = q11EdgeS000G005082P07AtanUp := by
  have hBridge1 : q11EdgeS000G005082P07AtanRatio = N3.frac (2193927343750000) (291010471286957201) := rfl
  have hInt2 : 0 < (291010471286957201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8289215898 : Int)-1) * 291010471286957201 < (2193927343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163530720712175702 rfl
  have hInt4 : (2193927343750000 : Int) * 1099511627776 ≤ (8289215898 : Int) * 291010471286957201 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127479750574781498 rfl
  have hBridge5 : (rup q11EdgeS000G005082P07AtanRatio) = N3.frac (8289215898) 1099511627776 := root129_rup_cert (8289215898 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P07AtanUp = N3.frac (4144607949) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8289215898 : Int) * 549755813888 = (4144607949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P07AtanRatio) = q11EdgeS000G005082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P07AtanH0 : Rat := ((8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G005082P07AtanH1 : Rat := ((2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G005082P07AtanH2 : Rat := ((1224375309502957813944759858205598185603089445017313841429154215535506934613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G005082P07AtanH3 : Rat := ((144682266263216460114040623604562763556063617956959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G005082P07AtanH4 : Rat := ((13297565615859237224136455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G005082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P07AtanP1 : Rat := ((68711100187077514609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082P07AtanP2 : Rat := ((4721215288918603663098916272280608422881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082P07AtanP3 : Rat := ((324399896721648290340460178471568536545062023078928727368529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082P07AtanP4 : Rat := ((22289873804318774260514642611705105493199021360632170688451117126255762124340161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082P07AtanP5 : Rat := ((1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082P07AtanP6 : Rat := ((105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082P07AtanH6_exact : hsum (-q11EdgeS000G005082P07AtanDown ^ 2) 6 0 = q11EdgeS000G005082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge8 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (-68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P07AtanH5_exact : hsum (-q11EdgeS000G005082P07AtanDown ^ 2) 5 1 = q11EdgeS000G005082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge8 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (-68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-68711100187077514609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH6)) = q11EdgeS000G005082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P07AtanDown ^ 2) 5 0 q11EdgeS000G005082P07AtanH6 q11EdgeS000G005082P07AtanH5 q11EdgeS000G005082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2671c8d6e8ca015a : q11EdgeS000G005082P07AtanH4 = N3.frac (13297565615859237224136455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanH4_exact : hsum (-q11EdgeS000G005082P07AtanDown ^ 2) 4 2 = q11EdgeS000G005082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge8 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (-68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P07AtanH4 = N3.frac (13297565615859237224136455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2671c8d6e8ca015a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-68711100187077514609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-68711100187077514609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH5) = N3.frac (-68711100187077514609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-68711100187077514609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297565615859237224136455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH5)) = N3.frac (13297565615859237224136455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297565615859237224136455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297565615859237224136455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH5)) = q11EdgeS000G005082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P07AtanDown ^ 2) 4 1 q11EdgeS000G005082P07AtanH5 q11EdgeS000G005082P07AtanH4 q11EdgeS000G005082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c88633dcf83c07d : q11EdgeS000G005082P07AtanH3 = N3.frac (144682266263216460114040623604562763556063617956959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanH3_exact : hsum (-q11EdgeS000G005082P07AtanDown ^ 2) 3 3 = q11EdgeS000G005082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge8 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (-68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P07AtanH3 = N3.frac (144682266263216460114040623604562763556063617956959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c88633dcf83c07d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P07AtanH4 = N3.frac (13297565615859237224136455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2671c8d6e8ca015a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-68711100187077514609 : Int) * (13297565615859237224136455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-913690363275541160596404907036484267671971095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH4) = N3.frac (-913690363275541160596404907036484267671971095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-913690363275541160596404907036484267671971095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144682266263216460114040623604562763556063617956959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH4)) = N3.frac (144682266263216460114040623604562763556063617956959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144682266263216460114040623604562763556063617956959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144682266263216460114040623604562763556063617956959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH4)) = q11EdgeS000G005082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P07AtanDown ^ 2) 3 2 q11EdgeS000G005082P07AtanH4 q11EdgeS000G005082P07AtanH3 q11EdgeS000G005082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ca5a7923aaa6b49 : q11EdgeS000G005082P07AtanH2 = N3.frac (1224375309502957813944759858205598185603089445017313841429154215535506934613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanH2_exact : hsum (-q11EdgeS000G005082P07AtanDown ^ 2) 2 4 = q11EdgeS000G005082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge8 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (-68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P07AtanH2 = N3.frac (1224375309502957813944759858205598185603089445017313841429154215535506934613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ca5a7923aaa6b49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P07AtanH3 = N3.frac (144682266263216460114040623604562763556063617956959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c88633dcf83c07d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-68711100187077514609 : Int) * (144682266263216460114040623604562763556063617956959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-9941277692505291293061961848869173071379103498019309823776392055714031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH3) = N3.frac (-9941277692505291293061961848869173071379103498019309823776392055714031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-9941277692505291293061961848869173071379103498019309823776392055714031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224375309502957813944759858205598185603089445017313841429154215535506934613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH3)) = N3.frac (1224375309502957813944759858205598185603089445017313841429154215535506934613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224375309502957813944759858205598185603089445017313841429154215535506934613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224375309502957813944759858205598185603089445017313841429154215535506934613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH3)) = q11EdgeS000G005082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P07AtanDown ^ 2) 2 3 q11EdgeS000G005082P07AtanH3 q11EdgeS000G005082P07AtanH2 q11EdgeS000G005082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_36393b49ca24d496 : q11EdgeS000G005082P07AtanH1 = N3.frac (2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanH1_exact : hsum (-q11EdgeS000G005082P07AtanDown ^ 2) 1 5 = q11EdgeS000G005082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge8 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (-68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P07AtanH1 = N3.frac (2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36393b49ca24d496
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P07AtanH2 = N3.frac (1224375309502957813944759858205598185603089445017313841429154215535506934613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ca5a7923aaa6b49
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68711100187077514609 : Int) * (1224375309502957813944759858205598185603089445017313841429154215535506934613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-84128174557841774500178276060112193783247002258275012215582990646982277730245037618284315261317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH2) = N3.frac (-84128174557841774500178276060112193783247002258275012215582990646982277730245037618284315261317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-84128174557841774500178276060112193783247002258275012215582990646982277730245037618284315261317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH2)) = N3.frac (2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH2)) = q11EdgeS000G005082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P07AtanDown ^ 2) 1 4 q11EdgeS000G005082P07AtanH2 q11EdgeS000G005082P07AtanH1 q11EdgeS000G005082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_07b87af4b352513f : q11EdgeS000G005082P07AtanH0 = N3.frac (8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanH0_exact : hsum (-q11EdgeS000G005082P07AtanDown ^ 2) 0 6 = q11EdgeS000G005082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge8 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (-68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P07AtanH0 = N3.frac (8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07b87af4b352513f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P07AtanH1 = N3.frac (2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36393b49ca24d496
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68711100187077514609 : Int) * (2466980898314093303391749892349772580172340476319675674276617474044016800998909590238902926096483963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-169508971663666151423159599464093618469618460907467516419204235429411673822690408143779237506296685187037125931666715467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH1) = N3.frac (-169508971663666151423159599464093618469618460907467516419204235429411673822690408143779237506296685187037125931666715467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-169508971663666151423159599464093618469618460907467516419204235429411673822690408143779237506296685187037125931666715467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH1)) = N3.frac (8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P07AtanDown ^ 2)) * q11EdgeS000G005082P07AtanH1)) = q11EdgeS000G005082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P07AtanDown ^ 2) 0 5 q11EdgeS000G005082P07AtanH1 q11EdgeS000G005082P07AtanH0 q11EdgeS000G005082P07AtanH1_exact hBridge33
theorem q11EdgeS000G005082P07AtanP0_exact : (q11EdgeS000G005082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_93ff91b37e59b0f6 : q11EdgeS000G005082P07AtanP1 = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanP1_exact : (q11EdgeS000G005082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P07AtanP1 = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93ff91b37e59b0f6
  have hBridge2 : q11EdgeS000G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge10 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (68711100187077514609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P07AtanP0 * (q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68711100187077514609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (68711100187077514609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P07AtanP0 * (q11EdgeS000G005082P07AtanDown ^ 2)) = q11EdgeS000G005082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07AtanDown ^ 2) 0 q11EdgeS000G005082P07AtanP0 q11EdgeS000G005082P07AtanP1 q11EdgeS000G005082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bfd4d13284123ca8 : q11EdgeS000G005082P07AtanP2 = N3.frac (4721215288918603663098916272280608422881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanP2_exact : (q11EdgeS000G005082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P07AtanP2 = N3.frac (4721215288918603663098916272280608422881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bfd4d13284123ca8
  have hBridge2 : q11EdgeS000G005082P07AtanP1 = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93ff91b37e59b0f6
  have hBridge3 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge10 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68711100187077514609 : Int) * (68711100187077514609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4721215288918603663098916272280608422881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P07AtanP1 * (q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (4721215288918603663098916272280608422881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4721215288918603663098916272280608422881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4721215288918603663098916272280608422881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P07AtanP1 * (q11EdgeS000G005082P07AtanDown ^ 2)) = q11EdgeS000G005082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07AtanDown ^ 2) 1 q11EdgeS000G005082P07AtanP1 q11EdgeS000G005082P07AtanP2 q11EdgeS000G005082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_67a454abdeb9201f : q11EdgeS000G005082P07AtanP3 = N3.frac (324399896721648290340460178471568536545062023078928727368529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanP3_exact : (q11EdgeS000G005082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P07AtanP3 = N3.frac (324399896721648290340460178471568536545062023078928727368529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67a454abdeb9201f
  have hBridge2 : q11EdgeS000G005082P07AtanP2 = N3.frac (4721215288918603663098916272280608422881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bfd4d13284123ca8
  have hBridge3 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge10 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4721215288918603663098916272280608422881 : Int) * (68711100187077514609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (324399896721648290340460178471568536545062023078928727368529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P07AtanP2 * (q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (324399896721648290340460178471568536545062023078928727368529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324399896721648290340460178471568536545062023078928727368529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (324399896721648290340460178471568536545062023078928727368529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P07AtanP2 * (q11EdgeS000G005082P07AtanDown ^ 2)) = q11EdgeS000G005082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07AtanDown ^ 2) 2 q11EdgeS000G005082P07AtanP2 q11EdgeS000G005082P07AtanP3 q11EdgeS000G005082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a87c354a2b6c6de6 : q11EdgeS000G005082P07AtanP4 = N3.frac (22289873804318774260514642611705105493199021360632170688451117126255762124340161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanP4_exact : (q11EdgeS000G005082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P07AtanP4 = N3.frac (22289873804318774260514642611705105493199021360632170688451117126255762124340161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a87c354a2b6c6de6
  have hBridge2 : q11EdgeS000G005082P07AtanP3 = N3.frac (324399896721648290340460178471568536545062023078928727368529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67a454abdeb9201f
  have hBridge3 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge10 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324399896721648290340460178471568536545062023078928727368529 : Int) * (68711100187077514609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22289873804318774260514642611705105493199021360632170688451117126255762124340161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P07AtanP3 * (q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (22289873804318774260514642611705105493199021360632170688451117126255762124340161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22289873804318774260514642611705105493199021360632170688451117126255762124340161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22289873804318774260514642611705105493199021360632170688451117126255762124340161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P07AtanP3 * (q11EdgeS000G005082P07AtanDown ^ 2)) = q11EdgeS000G005082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07AtanDown ^ 2) 3 q11EdgeS000G005082P07AtanP3 q11EdgeS000G005082P07AtanP4 q11EdgeS000G005082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9d69d195735e86b : q11EdgeS000G005082P07AtanP5 = N3.frac (1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanP5_exact : (q11EdgeS000G005082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P07AtanP5 = N3.frac (1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9d69d195735e86b
  have hBridge2 : q11EdgeS000G005082P07AtanP4 = N3.frac (22289873804318774260514642611705105493199021360632170688451117126255762124340161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a87c354a2b6c6de6
  have hBridge3 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge10 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22289873804318774260514642611705105493199021360632170688451117126255762124340161 : Int) * (68711100187077514609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P07AtanP4 * (q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P07AtanP4 * (q11EdgeS000G005082P07AtanDown ^ 2)) = q11EdgeS000G005082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07AtanDown ^ 2) 4 q11EdgeS000G005082P07AtanP4 q11EdgeS000G005082P07AtanP5 q11EdgeS000G005082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_18401f3eec9df758 : q11EdgeS000G005082P07AtanP6 = N3.frac (105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanP6_exact : (q11EdgeS000G005082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P07AtanP6 = N3.frac (105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18401f3eec9df758
  have hBridge2 : q11EdgeS000G005082P07AtanP5 = N3.frac (1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9d69d195735e86b
  have hBridge3 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8289215897 : Int) * (8289215897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (68711100187077514609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P07AtanDown ^ 2) = (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanDown) := pow_two q11EdgeS000G005082P07AtanDown
  have hBridge10 : (q11EdgeS000G005082P07AtanDown ^ 2) = N3.frac (68711100187077514609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1531561752125861922351859558971531899103423063916359212129401523417967748671231672773775343962912049 : Int) * (68711100187077514609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P07AtanP5 * (q11EdgeS000G005082P07AtanDown ^ 2)) = N3.frac (105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P07AtanP5 * (q11EdgeS000G005082P07AtanDown ^ 2)) = q11EdgeS000G005082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P07AtanDown ^ 2) 5 q11EdgeS000G005082P07AtanP5 q11EdgeS000G005082P07AtanP6 q11EdgeS000G005082P07AtanP5_exact hBridge19
def q11EdgeS000G005082P07AtanSeries : QI := ⟨((1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Rat) / (45045 * 2 ^ 520)), ((1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G005082P07AtanShifted : QI := ⟨((1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Rat) / (45045 * 2 ^ 520)), ((1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G005082P07AtanPositive : QI := ⟨((4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G005082P07AtanValue : QI := ⟨((859409883659 : Rat) / 549755813888), ((214852470915 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_b629d33d8227faf5 : q11EdgeS000G005082P07AtanSeries.lo = N3.frac (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f383a4ae87d6322 : q11EdgeS000G005082P07AtanSeries.hi = N3.frac (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanSeries_exact : atser q11EdgeS000G005082P07AtanRatio = q11EdgeS000G005082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P07AtanRatio q11EdgeS000G005082P07AtanDown q11EdgeS000G005082P07AtanUp q11EdgeS000G005082P07AtanH0 q11EdgeS000G005082P07AtanP6 q11EdgeS000G005082P07AtanSeries
    q11EdgeS000G005082P07AtanDown_exact q11EdgeS000G005082P07AtanUp_exact q11EdgeS000G005082P07AtanH0_exact q11EdgeS000G005082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P07AtanDown = N3.frac (8289215897) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P07AtanUp = N3.frac (4144607949) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082P07AtanH0 = N3.frac (8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07b87af4b352513f
  have hBridge7 : q11EdgeS000G005082P07AtanP6 = N3.frac (105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18401f3eec9df758
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8289215897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8289215897 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8289215897 : Int) * (8947326318599474597006336771390972050933960953692352004441815466177914598614532048983577369878171289240217453759638397832373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (74166319555781251605352595375149700326884482834523925082538911373782435521143953235650652226323586404058995569441257024283716612833581 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanH0) = N3.frac (74166319555781251605352595375149700326884482834523925082538911373782435521143953235650652226323586404058995569441257024283716612833581) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8289215897 : Int) * (105235292993016077190822427927945655754298268356693491702264752276954167271375583706259338637929510552349578800979623841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (872318063603161577026744372084463900230618732141875757774850575476895430086283601515579088242231626035965379298334497115897400377 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanP6) = N3.frac (872318063603161577026744372084463900230618732141875757774850575476895430086283601515579088242231626035965379298334497115897400377) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (872318063603161577026744372084463900230618732141875757774850575476895430086283601515579088242231626035965379298334497115897400377 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (872318063603161577026744372084463900230618732141875757774850575476895430086283601515579088242231626035965379298334497115897400377 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanP6) / (13 : Rat)) = N3.frac (872318063603161577026744372084463900230618732141875757774850575476895430086283601515579088242231626035965379298334497115897400377) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((74166319555781251605352595375149700326884482834523925082538911373782435521143953235650652226323586404058995569441257024283716612833581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (872318063603161577026744372084463900230618732141875757774850575476895430086283601515579088242231626035965379298334497115897400377 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanH0) - ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanP6) / (13 : Rat))) = N3.frac (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((74166319555781251605352595375149700326884482834523925082538911373782435521143953235650652226323586404058995569441257024283716612833581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (872318063603161577026744372084463900230618732141875757774850575476895430086283601515579088242231626035965379298334497115897400377 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1165600522538053544298333950149998589185636361864936166072708101703362427859360216378538870740869281589398104524504443431109980264397017392486213686178483957633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanH0) + ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanP6) / (13 : Rat))) = N3.frac (1165600522538053544298333950149998589185636361864936166072708101703362427859360216378538870740869281589398104524504443431109980264397017392486213686178483957633) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4144607949 : Int) * 1099511627776 - (8289215897 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082P07AtanUp - q11EdgeS000G005082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1165600522538053544298333950149998589185636361864936166072708101703362427859360216378538870740869281589398104524504443431109980264397017392486213686178483957633 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanH0) + ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P07AtanUp - q11EdgeS000G005082P07AtanDown)) = N3.frac (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P07AtanSeries.lo = N3.frac (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b629d33d8227faf5
  have hBridge52 : q11EdgeS000G005082P07AtanSeries.hi = N3.frac (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f383a4ae87d6322
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanH0) - ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanP6) / (13 : Rat))) = q11EdgeS000G005082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanH0) + ((q11EdgeS000G005082P07AtanDown * q11EdgeS000G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P07AtanUp - q11EdgeS000G005082P07AtanDown)) = q11EdgeS000G005082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aaf2005577f65229 : q11EdgeS000G005082P07AtanShifted.lo = N3.frac (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8483987c995a5cc5 : q11EdgeS000G005082P07AtanShifted.hi = N3.frac (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanShifted_exact : atanS q11EdgeS000G005082P07AtanReduced = q11EdgeS000G005082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P07AtanReduced q11EdgeS000G005082P07AtanRatio q11EdgeS000G005082P07AtanIndex q11EdgeS000G005082P07AtanSeries q11EdgeS000G005082P07AtanShifted
    q11EdgeS000G005082P07AtanIndex_exact q11EdgeS000G005082P07AtanRatio_exact q11EdgeS000G005082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P07AtanSeries.lo = N3.frac (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b629d33d8227faf5
  have hBridge5 : q11EdgeS000G005082P07AtanSeries.hi = N3.frac (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f383a4ae87d6322
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P07AtanSeries.lo) = N3.frac (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P07AtanSeries.hi) = N3.frac (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P07AtanShifted.lo = N3.frac (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf2005577f65229
  have hBridge17 : q11EdgeS000G005082P07AtanShifted.hi = N3.frac (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8483987c995a5cc5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P07AtanSeries.lo) = q11EdgeS000G005082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P07AtanSeries.hi) = q11EdgeS000G005082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7967256fa5c39d1d : q11EdgeS000G005082P07AtanPositive.lo = N3.frac (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a5482482057046d : q11EdgeS000G005082P07AtanPositive.hi = N3.frac (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P07AtanPositive_exact : atanP q11EdgeS000G005082P07AtanMagnitude = q11EdgeS000G005082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P07AtanMagnitude q11EdgeS000G005082P07AtanReduced q11EdgeS000G005082P07AtanShifted q11EdgeS000G005082P07AtanPositive
    q11EdgeS000G005082P07AtanReduced_exact q11EdgeS000G005082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P07AtanMagnitude = N3.frac (291010471286957201) (2193927343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2193927343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193927343749999 rfl
  have hInt7 : (1 : Int) * 2193927343750000 < (291010471286957201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288816543943207200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P07AtanShifted.lo = N3.frac (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf2005577f65229
  have hBridge24 : q11EdgeS000G005082P07AtanShifted.hi = N3.frac (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8483987c995a5cc5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1165600522678672707747317820212582636401669538107381769409051727193813153105685086353675213099188470001893100365398847543473741592722471456959754497800324935553 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P07AtanShifted.hi) = N3.frac (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1165600522538053544298333944104834408415726633069597667527373273105174614116161214998824382685983951091452746021541361912444811835156938855028148673009499345023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P07AtanShifted.lo) = N3.frac (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P07AtanPositive.lo = N3.frac (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7967256fa5c39d1d
  have hBridge46 : q11EdgeS000G005082P07AtanPositive.hi = N3.frac (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a5482482057046d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P07AtanShifted.hi) = q11EdgeS000G005082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P07AtanShifted.lo) = q11EdgeS000G005082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P07AtanValue_exact : atanI q11EdgeS000G005082P07AtanArgument = q11EdgeS000G005082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P07AtanArgument q11EdgeS000G005082P07AtanMagnitude q11EdgeS000G005082P07AtanPositive q11EdgeS000G005082P07AtanValue
    q11EdgeS000G005082P07AtanMagnitude_exact q11EdgeS000G005082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P07AtanArgument = N3.frac (291010471286957201) (2193927343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2193927343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193927343749999 rfl
  have hInt7 : (0 : Int) * 2193927343750000 ≤ (291010471286957201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291010471286957201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P07AtanPositive.lo = N3.frac (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7967256fa5c39d1d
  have hBridge10 : q11EdgeS000G005082P07AtanPositive.hi = N3.frac (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a5482482057046d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718819767318 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2285930832046159360057477050072823823045631060775618136336239737074136055320745194346392209589185946604150820634892415138983466072342290800136917307892578240112748749737951232 rfl
  have hInt13 : (4610042530058732368100853685362115819689382550905369881710593045855271318389093248643942655354583403105221620456883415521612765440107687860088971968930837855652531279192874307 : Int) * 1099511627776 < ((1718819767318 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 663066766607474850637405547799160253186341758504578932509257456443670881860226112147945816587221108573082993095626452833220360349845859801606753197376260159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P07AtanPositive.lo) = N3.frac (1718819767318) 1099511627776 := root129_rdn_cert (1718819767318 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718819767320 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2285930848258445236849621055468657664968852516411918936492494215787791558199473080586954705315152007800192236790664361715116255588208157942689799850246530745878453218101428223 rfl
  have hInt17 : (4610042530061414465807115242037248695408726541398654822345538586032159336413632392924421758674773318973601062707666297004755803438767559356816667542707253034750154966191874749 : Int) * 1099511627776 ≤ (1718819767320 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 663066750395188973845261542403326411263120302868278132353002977730015378981498225907383320861255047377041576939854506257087570833979992659053870655022307654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G005082P07AtanPositive.hi) = N3.frac (1718819767320) 1099511627776 := root129_rup_cert (1718819767320 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P07AtanValue.lo = N3.frac (859409883659) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G005082P07AtanValue.hi = N3.frac (214852470915) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718819767318 : Int) * 549755813888 = (859409883659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P07AtanPositive.lo) = q11EdgeS000G005082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718819767320 : Int) * 137438953472 = (214852470915 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P07AtanPositive.hi) = q11EdgeS000G005082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P07 : EV := ⟨⟨((-521468859141 : Rat) / 549755813888), ((-130367214785 : Rat) / 137438953472)⟩, ⟨((136309833509 : Rat) / 549755813888), ((545239334039 : Rat) / 2199023255552)⟩, ⟨((859409883659 : Rat) / 549755813888), ((214852470915 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G005082P07AtU_exact : edge q11EdgeS000G005082P07U q11EdgeS000G005082Y = q11EdgeS000G005082P07 := by
  refine q11Edge082_exact q11EdgeS000G005082P07U q11EdgeS000G005082Y q11EdgeS000G005082P07LogArgument q11EdgeS000G005082P07AtanArgument q11EdgeS000G005082P07LogValue q11EdgeS000G005082P07AtanValue q11EdgeS000G005082P07
    q11EdgeS000G005082P07LogArgument_exact q11EdgeS000G005082P07AtanArgument_exact q11EdgeS000G005082P07LogValue_exact q11EdgeS000G005082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P07U = N3.frac (12513450265339159643) (9765798784238425625) := rfl
  have hBridge5 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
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
  have hInt17 : 0 < (9765798784238425625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9765798784238425624 rfl
  have hInt18 : (0 : Int) * 9765798784238425625 ≤ (12513450265339159643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12513450265339159643 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P07LogValue.lo = N3.frac (136309833509) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G005082P07LogValue.hi = N3.frac (545239334039) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136309833509 : Int) * (549755813888 : Int) = (136309833509 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.lo) = N3.frac (136309833509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545239334039 : Int) * (2199023255552 : Int) = (545239334039 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.hi) = N3.frac (545239334039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P07AtanValue.lo = N3.frac (859409883659) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G005082P07AtanValue.hi = N3.frac (214852470915) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136309833509 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413445980379 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413445980379) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9765798784238425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5368804658895436585715630080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12513450265339159643 : Int) * (-413445980379 : Int) * (5368804658895436585715630080000 : Int) = (-5173635712877006541540126644697 : Int) * 9765798784238425625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.lo) - (1 : Rat))) = N3.frac (-5173635712877006541540126644697) (5368804658895436585715630080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (859409883659 : Int) * (536880465889543658571563008 : Int) = (8107576225968491523359375 : Int) * 15625278054781481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P07AtanValue.lo) = N3.frac (8107576225968491523359375) (536880465889543658571563008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5368804658895436585715630080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5368804658895436585715630080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5173635712877006541540126644697 : Int) * 536880465889543658571563008 + (8107576225968491523359375 : Int) * 5368804658895436585715630080000) * (5368804658895436585715630080000 : Int) = (-5092559950617321626306532894697 : Int) * 5368804658895436585715630080000 * 536880465889543658571563008 := rfl
  have hBridge57 : ((q11EdgeS000G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P07AtanValue.lo)) = N3.frac (-5092559950617321626306532894697) (5368804658895436585715630080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545239334039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653783921513 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653783921513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9765798784238425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21475218635581746342862520320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12513450265339159643 : Int) * (-1653783921513 : Int) * (21475218635581746342862520320000 : Int) = (-20694542851470485815364489099859 : Int) * 9765798784238425625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.hi) - (1 : Rat))) = N3.frac (-20694542851470485815364489099859) (21475218635581746342862520320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134220116472385914642890752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (214852470915 : Int) * (134220116472385914642890752 : Int) = (2026894056494481352734375 : Int) * 15625278054781481 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P07AtanValue.hi) = N3.frac (2026894056494481352734375) (134220116472385914642890752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21475218635581746342862520320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134220116472385914642890752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21475218635581746342862520320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20694542851470485815364489099859 : Int) * 134220116472385914642890752 + (2026894056494481352734375 : Int) * 21475218635581746342862520320000) * (21475218635581746342862520320000 : Int) = (-20370239802431368798926989099859 : Int) * 21475218635581746342862520320000 * 134220116472385914642890752 := rfl
  have hBridge77 : ((q11EdgeS000G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P07AtanValue.hi)) = N3.frac (-20370239802431368798926989099859) (21475218635581746342862520320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5368804658895436585715630080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1042937718282 : Int) * 5368804658895436585715630080000 ≤ (-5092559950617321626306532894697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60469726860183947977454256128 rfl
  have hInt80 : (-5092559950617321626306532894697 : Int) * 1099511627776 < ((-1042937718282 : Int)+1) * 5368804658895436585715630080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5308334932035252637738175823871 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P07AtanValue.lo))) = N3.frac (-1042937718282) 1099511627776 := root129_rdn_cert (-1042937718282 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21475218635581746342862520320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1042937718280 : Int)-1) * 21475218635581746342862520320000 < (-20370239802431368798926989099859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20457619246361425249219867836415 rfl
  have hInt84 : (-20370239802431368798926989099859 : Int) * 1099511627776 ≤ (-1042937718280 : Int) * 21475218635581746342862520320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017599389220321093642652483584 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P07AtanValue.hi))) = N3.frac (-1042937718280) 1099511627776 := root129_rup_cert (-1042937718280 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P07.g.lo = N3.frac (-521468859141) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1042937718282 : Int) * 549755813888 = (-521468859141 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P07AtanValue.lo))) = q11EdgeS000G005082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P07.g.hi = N3.frac (-130367214785) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1042937718280 : Int) * 137438953472 = (-130367214785 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P07AtanValue.hi))) = q11EdgeS000G005082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P07.l.lo = N3.frac (136309833509) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136309833509 : Int) * 549755813888 = (136309833509 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.lo) = q11EdgeS000G005082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P07.l.hi = N3.frac (545239334039) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545239334039 : Int) * 2199023255552 = (545239334039 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P07LogValue.hi) = q11EdgeS000G005082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P07.a.lo = N3.frac (859409883659) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (859409883659 : Int) * 549755813888 = (859409883659 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G005082P07AtanValue.lo = q11EdgeS000G005082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P07.a.hi = N3.frac (214852470915) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214852470915 : Int) * 137438953472 = (214852470915 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G005082P07AtanValue.hi = q11EdgeS000G005082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P07_exact : edge (q11EdgeS000G005082X - pinnedEdge 7) q11EdgeS000G005082Y = q11EdgeS000G005082P07 := by
  rw [q11EdgeS000G005082P07U_exact]
  exact q11EdgeS000G005082P07AtU_exact

end Li2Lean.P0.Q11Data
end
