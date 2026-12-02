/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082E2U : Rat := ((492285396798687640721 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082E2LogArgument : Rat := ((290252635978072647928813368472477177399841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082E2AtanArgument : Rat := ((492285396798687640721 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082E2U_exact : q11EdgeS002G019082X - 2 = q11EdgeS002G019082E2U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 1 - (2 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (492285396798687640721 : Int) * 1257308437913362645000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082X - (2 : Rat)) = N3.frac (492285396798687640721) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082E2U = N3.frac (492285396798687640721) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (492285396798687640721 : Int) * 1257308437913362645000 = (492285396798687640721 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X - (2 : Rat)) = q11EdgeS002G019082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082E2LogArgument_exact : q11EdgeS002G019082E2U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082E2LogArgument := by
  have hBridge1 : q11EdgeS002G019082E2U = N3.frac (492285396798687640721) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492285396798687640721 : Int) * (492285396798687640721 : Int) * (1580824508048140089032503051281396025000000 : Int) = (242344911901241339623188368472477177399841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082E2U * q11EdgeS002G019082E2U) = N3.frac (242344911901241339623188368472477177399841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2U ^ 2) = (q11EdgeS002G019082E2U * q11EdgeS002G019082E2U) := pow_two q11EdgeS002G019082E2U
  have hBridge8 : (q11EdgeS002G019082E2U ^ 2) = N3.frac (242344911901241339623188368472477177399841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((242344911901241339623188368472477177399841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (290252635978072647928813368472477177399841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082E2U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (290252635978072647928813368472477177399841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082E2LogArgument = N3.frac (290252635978072647928813368472477177399841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290252635978072647928813368472477177399841 : Int) * 1580824508048140089032503051281396025000000 = (290252635978072647928813368472477177399841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082E2U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082E2AtanArgument_exact : q11EdgeS002G019082E2U / q11EdgeS002G019082Y = q11EdgeS002G019082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G019082E2U = N3.frac (492285396798687640721) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (492285396798687640721 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (492285396798687640721 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082E2U / q11EdgeS002G019082Y) = N3.frac (492285396798687640721) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082E2AtanArgument = N3.frac (492285396798687640721) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (492285396798687640721 : Int) * 218878331675000000000 = (492285396798687640721 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082E2U / q11EdgeS002G019082Y) = q11EdgeS002G019082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082E2LogK : Int := -2
def q11EdgeS002G019082E2LogDown : Rat := ((403759110041 : Rat) / 549755813888)
def q11EdgeS002G019082E2LogUp : Rat := ((807518220083 : Rat) / 1099511627776)
def q11EdgeS002G019082E2LogY : Rat := ((-145996703847 : Rat) / 953514923929)
theorem q11EdgeS002G019082E2LogK_exact : logRed q11EdgeS002G019082E2LogArgument = q11EdgeS002G019082E2LogK := by
  have hBridge1 : q11EdgeS002G019082E2LogArgument = N3.frac (290252635978072647928813368472477177399841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (383582740521066238192660625015984352681761 : Int) * 290252635978072647928813368472477177399841 + (-70429007764688625805341206842998800185653 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082E2LogArgument.num = (290252635978072647928813368472477177399841 : Int) ∧ q11EdgeS002G019082E2LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (383582740521066238192660625015984352681761) (-70429007764688625805341206842998800185653) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 290252635978072647928813368472477177399841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (290252635978072647928813368472477177399841 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 290252635978072647928813368472477177399841 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197603063506017511129062881410174503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290252635978072647928813368472477177399841 : Int) * 8 * (197603063506017511129062881410174503125000 : Int) = (290252635978072647928813368472477177399841 : Int) * 1580824508048140089032503051281396025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G019082E2LogArgument / pow2z (-3 : Int)) = N3.frac (290252635978072647928813368472477177399841) (197603063506017511129062881410174503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (197603063506017511129062881410174503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197603063506017511129062881410174503124999 rfl
  have hInt42 : (4 : Int) * 197603063506017511129062881410174503125000 < (290252635978072647928813368472477177399841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80345653910147899270188579776733519699522 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G019082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G019082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 290252635978072647928813368472477177399841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G019082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G019082E2LogDown_exact : rdn (q11EdgeS002G019082E2LogArgument / pow2z q11EdgeS002G019082E2LogK) = q11EdgeS002G019082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G019082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G019082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G019082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G019082E2LogArgument = N3.frac (290252635978072647928813368472477177399841) (1580824508048140089032503051281396025000000) := rfl
  have hInt11 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (290252635978072647928813368472477177399841 : Int) * 4 * (395206127012035022258125762820349006250000 : Int) = (290252635978072647928813368472477177399841 : Int) * 1580824508048140089032503051281396025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082E2LogArgument / pow2z q11EdgeS002G019082E2LogK) = N3.frac (290252635978072647928813368472477177399841) (395206127012035022258125762820349006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (395206127012035022258125762820349006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (807518220082 : Int) * 395206127012035022258125762820349006250000 ≤ (290252635978072647928813368472477177399841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266096800863173387286338120871603601083616 rfl
  have hInt19 : (290252635978072647928813368472477177399841 : Int) * 1099511627776 < ((807518220082 : Int)+1) * 395206127012035022258125762820349006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129109326148861634971787641948745405166383 rfl
  have hBridge20 : (rdn (q11EdgeS002G019082E2LogArgument / pow2z q11EdgeS002G019082E2LogK)) = N3.frac (807518220082) 1099511627776 := root129_rdn_cert (807518220082 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G019082E2LogDown = N3.frac (403759110041) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (807518220082 : Int) * 549755813888 = (403759110041 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G019082E2LogArgument / pow2z q11EdgeS002G019082E2LogK)) = q11EdgeS002G019082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G019082E2LogUp_exact : rup (q11EdgeS002G019082E2LogArgument / pow2z q11EdgeS002G019082E2LogK) = q11EdgeS002G019082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G019082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G019082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G019082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G019082E2LogArgument = N3.frac (290252635978072647928813368472477177399841) (1580824508048140089032503051281396025000000) := rfl
  have hInt18 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290252635978072647928813368472477177399841 : Int) * 4 * (395206127012035022258125762820349006250000 : Int) = (290252635978072647928813368472477177399841 : Int) * 1580824508048140089032503051281396025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G019082E2LogArgument / pow2z q11EdgeS002G019082E2LogK) = N3.frac (290252635978072647928813368472477177399841) (395206127012035022258125762820349006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (395206127012035022258125762820349006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((807518220083 : Int)-1) * 395206127012035022258125762820349006250000 < (290252635978072647928813368472477177399841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266096800863173387286338120871603601083615 rfl
  have hInt26 : (290252635978072647928813368472477177399841 : Int) * 1099511627776 ≤ (807518220083 : Int) * 395206127012035022258125762820349006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129109326148861634971787641948745405166384 rfl
  have hBridge27 : (rup (q11EdgeS002G019082E2LogArgument / pow2z q11EdgeS002G019082E2LogK)) = N3.frac (807518220083) 1099511627776 := root129_rup_cert (807518220083 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G019082E2LogUp = N3.frac (807518220083) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (807518220083 : Int) * 1099511627776 = (807518220083 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G019082E2LogArgument / pow2z q11EdgeS002G019082E2LogK)) = q11EdgeS002G019082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G019082E2LogY_exact : logCoordinate q11EdgeS002G019082E2LogDown = q11EdgeS002G019082E2LogY := by
  have hBridge1 : q11EdgeS002G019082E2LogDown = N3.frac (403759110041) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((403759110041 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-145996703847 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082E2LogDown - (1 : Rat)) = N3.frac (-145996703847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((403759110041 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (953514923929 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082E2LogDown + (1 : Rat)) = N3.frac (953514923929) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-145996703847 : Int) * 549755813888 * (953514923929 : Int) = (-145996703847 : Int) * 549755813888 * (953514923929 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082E2LogDown - (1 : Rat)) / (q11EdgeS002G019082E2LogDown + (1 : Rat))) = N3.frac (-145996703847) (953514923929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082E2LogDown = ((q11EdgeS002G019082E2LogDown - (1 : Rat)) / (q11EdgeS002G019082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082E2LogDown = N3.frac (-145996703847) (953514923929) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt23 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-145996703847 : Int) * 953514923929 = (-145996703847 : Int) * 953514923929 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082E2LogDown = q11EdgeS002G019082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082E2LogH0 : Rat := ((241081853382451969236941674802597768407806395662619934424745407563948534679541191645771259511335886124449309604038732623692 : Rat) / 239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385)
def q11EdgeS002G019082E2LogH1 : Rat := ((266839313562219107914064835014857535526150934248472155424727094133815310370595802289746078085878369 : Rat) / 789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955)
def q11EdgeS002G019082E2LogH2 : Rat := ((58857382075500018337157203577797182104547325246402596288521619530866090592 : Rat) / 289351473458153812321884279404342955383024055708521732452681471784720869585)
def q11EdgeS002G019082E2LogH3 : Rat := ((9261887362722208883280157551861520669108502985815 : Rat) / 63650336552321534921642847548127363757550109387437)
def q11EdgeS002G019082E2LogH4 : Rat := ((10192933149516290846162132 : Rat) / 90009880305377339022907059)
def q11EdgeS002G019082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082E2LogP1 : Rat := ((21315037534188624599409 : Rat) / 909190710155326656797041)
def q11EdgeS002G019082E2LogP2 : Rat := ((454330825083869881988512677674314205723149281 : Rat) / 826627747432747206774582435689965763085066355681)
def q11EdgeS002G019082E2LogP3 : Rat := ((9684078589601573202437903686780414430864359992023440102286531374929 : Rat) / 751562268722477434602296829621670013981880664177978525851120705934339921)
def q11EdgeS002G019082E2LogP4 : Rat := ((206416498621389970360021367846227552055065761173836359017148803303912164550618092610816961 : Rat) / 683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761)
def q11EdgeS002G019082E2LogP5 : Rat := ((4399775415790721702838871032602290426377340439376847365134992640917399794420153054619934006340877186208847776049 : Rat) / 621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201)
def q11EdgeS002G019082E2LogP6 : Rat := ((93781378129579595260252021708280142519200296322904854805893645001806085951850653643729045773122943971217961934527172234334703169755041 : Rat) / 564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241)
theorem q11EdgeS002G019082E2LogH6_exact : hsum (q11EdgeS002G019082E2LogY ^ 2) 6 0 = q11EdgeS002G019082E2LogH6 := by
  have hBridge1 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt2 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge6 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge8 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082E2LogH5_exact : hsum (q11EdgeS002G019082E2LogY ^ 2) 5 1 = q11EdgeS002G019082E2LogH5 := by
  have hBridge1 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt2 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge6 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge8 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21315037534188624599409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 909190710155326656797041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH6)) = q11EdgeS002G019082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 5 0 q11EdgeS002G019082E2LogH6 q11EdgeS002G019082E2LogH5 q11EdgeS002G019082E2LogH6_exact hBridge32
theorem q11EdgeS002G019082E2LogH4_exact : hsum (q11EdgeS002G019082E2LogY ^ 2) 4 2 = q11EdgeS002G019082E2LogH4 := by
  have hBridge1 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt2 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge6 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge8 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E2LogH4 = N3.frac (10192933149516290846162132) (90009880305377339022907059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10001097811708593224767451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21315037534188624599409 : Int) * (1 : Int) * (10001097811708593224767451 : Int) = (21315037534188624599409 : Int) * 909190710155326656797041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH5) = N3.frac (21315037534188624599409) (10001097811708593224767451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10001097811708593224767451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90009880305377339022907059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10001097811708593224767451 + (21315037534188624599409 : Int) * 9) * (90009880305377339022907059 : Int) = (10192933149516290846162132 : Int) * 9 * 10001097811708593224767451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH5)) = N3.frac (10192933149516290846162132) (90009880305377339022907059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90009880305377339022907059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90009880305377339022907059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10192933149516290846162132 : Int) * 90009880305377339022907059 = (10192933149516290846162132 : Int) * 90009880305377339022907059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH5)) = q11EdgeS002G019082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 4 1 q11EdgeS002G019082E2LogH5 q11EdgeS002G019082E2LogH4 q11EdgeS002G019082E2LogH5_exact hBridge32
theorem q11EdgeS002G019082E2LogH3_exact : hsum (q11EdgeS002G019082E2LogY ^ 2) 3 3 = q11EdgeS002G019082E2LogH3 := by
  have hBridge1 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt2 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge6 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge8 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E2LogH3 = N3.frac (9261887362722208883280157551861520669108502985815) (63650336552321534921642847548127363757550109387437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E2LogH4 = N3.frac (10192933149516290846162132) (90009880305377339022907059) := rfl
  have hInt19 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90009880305377339022907059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9092905221760219274520406792589623393935729912491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21315037534188624599409 : Int) * (10192933149516290846162132 : Int) * (9092905221760219274520406792589623393935729912491 : Int) = (24140305851712801251392965610271039310396153332 : Int) * 909190710155326656797041 * 90009880305377339022907059 := rfl
  have hBridge23 : ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH4) = N3.frac (24140305851712801251392965610271039310396153332) (9092905221760219274520406792589623393935729912491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9092905221760219274520406792589623393935729912491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63650336552321534921642847548127363757550109387437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9092905221760219274520406792589623393935729912491 + (24140305851712801251392965610271039310396153332 : Int) * 7) * (63650336552321534921642847548127363757550109387437 : Int) = (9261887362722208883280157551861520669108502985815 : Int) * 7 * 9092905221760219274520406792589623393935729912491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH4)) = N3.frac (9261887362722208883280157551861520669108502985815) (63650336552321534921642847548127363757550109387437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63650336552321534921642847548127363757550109387437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63650336552321534921642847548127363757550109387437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9261887362722208883280157551861520669108502985815 : Int) * 63650336552321534921642847548127363757550109387437 = (9261887362722208883280157551861520669108502985815 : Int) * 63650336552321534921642847548127363757550109387437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH4)) = q11EdgeS002G019082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 3 2 q11EdgeS002G019082E2LogH4 q11EdgeS002G019082E2LogH3 q11EdgeS002G019082E2LogH4_exact hBridge32
theorem q11EdgeS002G019082E2LogH2_exact : hsum (q11EdgeS002G019082E2LogY ^ 2) 2 4 = q11EdgeS002G019082E2LogH2 := by
  have hBridge1 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt2 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge6 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge8 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E2LogH2 = N3.frac (58857382075500018337157203577797182104547325246402596288521619530866090592) (289351473458153812321884279404342955383024055708521732452681471784720869585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E2LogH3 = N3.frac (9261887362722208883280157551861520669108502985815) (63650336552321534921642847548127363757550109387437) := rfl
  have hInt19 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63650336552321534921642847548127363757550109387437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57870294691630762464376855880868591076604811141704346490536294356944173917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21315037534188624599409 : Int) * (9261887362722208883280157551861520669108502985815 : Int) * (57870294691630762464376855880868591076604811141704346490536294356944173917 : Int) = (197417476773851174556069539385718205588502820939649959597065034784383335 : Int) * 909190710155326656797041 * 63650336552321534921642847548127363757550109387437 := rfl
  have hBridge23 : ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH3) = N3.frac (197417476773851174556069539385718205588502820939649959597065034784383335) (57870294691630762464376855880868591076604811141704346490536294356944173917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57870294691630762464376855880868591076604811141704346490536294356944173917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (289351473458153812321884279404342955383024055708521732452681471784720869585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57870294691630762464376855880868591076604811141704346490536294356944173917 + (197417476773851174556069539385718205588502820939649959597065034784383335 : Int) * 5) * (289351473458153812321884279404342955383024055708521732452681471784720869585 : Int) = (58857382075500018337157203577797182104547325246402596288521619530866090592 : Int) * 5 * 57870294691630762464376855880868591076604811141704346490536294356944173917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH3)) = N3.frac (58857382075500018337157203577797182104547325246402596288521619530866090592) (289351473458153812321884279404342955383024055708521732452681471784720869585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (289351473458153812321884279404342955383024055708521732452681471784720869585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (289351473458153812321884279404342955383024055708521732452681471784720869585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58857382075500018337157203577797182104547325246402596288521619530866090592 : Int) * 289351473458153812321884279404342955383024055708521732452681471784720869585 = (58857382075500018337157203577797182104547325246402596288521619530866090592 : Int) * 289351473458153812321884279404342955383024055708521732452681471784720869585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH3)) = q11EdgeS002G019082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 2 3 q11EdgeS002G019082E2LogH3 q11EdgeS002G019082E2LogH2 q11EdgeS002G019082E2LogH3_exact hBridge32
theorem q11EdgeS002G019082E2LogH1_exact : hsum (q11EdgeS002G019082E2LogY ^ 2) 1 5 = q11EdgeS002G019082E2LogH1 := by
  have hBridge1 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt2 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge6 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge8 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E2LogH1 = N3.frac (266839313562219107914064835014857535526150934248472155424727094133815310370595802289746078085878369) (789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E2LogH2 = N3.frac (58857382075500018337157203577797182104547325246402596288521619530866090592) (289351473458153812321884279404342955383024055708521732452681471784720869585) := rfl
  have hInt19 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289351473458153812321884279404342955383024055708521732452681471784720869585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263075671637909016925693491887643202153883194234229666221286776526972895971100292868815864374897985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21315037534188624599409 : Int) * (58857382075500018337157203577797182104547325246402596288521619530866090592 : Int) * (263075671637909016925693491887643202153883194234229666221286776526972895971100292868815864374897985 : Int) = (1254547308103363662790447709071444457422580004747496401146772535614138133165169806976737903660128 : Int) * 909190710155326656797041 * 289351473458153812321884279404342955383024055708521732452681471784720869585 := rfl
  have hBridge23 : ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH2) = N3.frac (1254547308103363662790447709071444457422580004747496401146772535614138133165169806976737903660128) (263075671637909016925693491887643202153883194234229666221286776526972895971100292868815864374897985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263075671637909016925693491887643202153883194234229666221286776526972895971100292868815864374897985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 263075671637909016925693491887643202153883194234229666221286776526972895971100292868815864374897985 + (1254547308103363662790447709071444457422580004747496401146772535614138133165169806976737903660128 : Int) * 3) * (789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955 : Int) = (266839313562219107914064835014857535526150934248472155424727094133815310370595802289746078085878369 : Int) * 3 * 263075671637909016925693491887643202153883194234229666221286776526972895971100292868815864374897985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH2)) = N3.frac (266839313562219107914064835014857535526150934248472155424727094133815310370595802289746078085878369) (789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (266839313562219107914064835014857535526150934248472155424727094133815310370595802289746078085878369 : Int) * 789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955 = (266839313562219107914064835014857535526150934248472155424727094133815310370595802289746078085878369 : Int) * 789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH2)) = q11EdgeS002G019082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 1 4 q11EdgeS002G019082E2LogH2 q11EdgeS002G019082E2LogH1 q11EdgeS002G019082E2LogH2_exact hBridge32
theorem q11EdgeS002G019082E2LogH0_exact : hsum (q11EdgeS002G019082E2LogY ^ 2) 0 6 = q11EdgeS002G019082E2LogH0 := by
  have hBridge1 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt2 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge6 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge8 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E2LogH0 = N3.frac (241081853382451969236941674802597768407806395662619934424745407563948534679541191645771259511335886124449309604038732623692) (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E2LogH1 = N3.frac (266839313562219107914064835014857535526150934248472155424727094133815310370595802289746078085878369) (789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955) := rfl
  have hInt19 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21315037534188624599409 : Int) * (266839313562219107914064835014857535526150934248472155424727094133815310370595802289746078085878369 : Int) * (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 : Int) = (1895896661391942662715844841626193879501392260419058427016076293985434831185749507502741811423117543173659895617507761307 : Int) * 909190710155326656797041 * 789227014913727050777080475662929606461649582702688998663860329580918687913300878606447593124693955 := rfl
  have hBridge23 : ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH1) = N3.frac (1895896661391942662715844841626193879501392260419058427016076293985434831185749507502741811423117543173659895617507761307) (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 + (1895896661391942662715844841626193879501392260419058427016076293985434831185749507502741811423117543173659895617507761307 : Int) * 1) * (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 : Int) = (241081853382451969236941674802597768407806395662619934424745407563948534679541191645771259511335886124449309604038732623692 : Int) * 1 * 239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH1)) = N3.frac (241081853382451969236941674802597768407806395662619934424745407563948534679541191645771259511335886124449309604038732623692) (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (241081853382451969236941674802597768407806395662619934424745407563948534679541191645771259511335886124449309604038732623692 : Int) * 239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 = (241081853382451969236941674802597768407806395662619934424745407563948534679541191645771259511335886124449309604038732623692 : Int) * 239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082E2LogY ^ 2) * q11EdgeS002G019082E2LogH1)) = q11EdgeS002G019082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 0 5 q11EdgeS002G019082E2LogH1 q11EdgeS002G019082E2LogH0 q11EdgeS002G019082E2LogH1_exact hBridge32
theorem q11EdgeS002G019082E2LogP0_exact : (q11EdgeS002G019082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082E2LogP0 := by
  have hBridge1 : q11EdgeS002G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082E2LogP1_exact : (q11EdgeS002G019082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082E2LogP1 := by
  have hBridge1 : q11EdgeS002G019082E2LogP1 = N3.frac (21315037534188624599409) (909190710155326656797041) := rfl
  have hBridge2 : q11EdgeS002G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt4 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge8 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge10 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21315037534188624599409 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 1 * 909190710155326656797041 := rfl
  have hBridge15 : (q11EdgeS002G019082E2LogP0 * (q11EdgeS002G019082E2LogY ^ 2)) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21315037534188624599409 : Int) * 909190710155326656797041 = (21315037534188624599409 : Int) * 909190710155326656797041 := rfl
  have hBridge19 : (q11EdgeS002G019082E2LogP0 * (q11EdgeS002G019082E2LogY ^ 2)) = q11EdgeS002G019082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 0 q11EdgeS002G019082E2LogP0 q11EdgeS002G019082E2LogP1 q11EdgeS002G019082E2LogP0_exact hBridge19
theorem q11EdgeS002G019082E2LogP2_exact : (q11EdgeS002G019082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082E2LogP2 := by
  have hBridge1 : q11EdgeS002G019082E2LogP2 = N3.frac (454330825083869881988512677674314205723149281) (826627747432747206774582435689965763085066355681) := rfl
  have hBridge2 : q11EdgeS002G019082E2LogP1 = N3.frac (21315037534188624599409) (909190710155326656797041) := rfl
  have hBridge3 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt4 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge8 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge10 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge9.trans hBridge8
  have hInt11 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (826627747432747206774582435689965763085066355681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21315037534188624599409 : Int) * (21315037534188624599409 : Int) * (826627747432747206774582435689965763085066355681 : Int) = (454330825083869881988512677674314205723149281 : Int) * 909190710155326656797041 * 909190710155326656797041 := rfl
  have hBridge15 : (q11EdgeS002G019082E2LogP1 * (q11EdgeS002G019082E2LogY ^ 2)) = N3.frac (454330825083869881988512677674314205723149281) (826627747432747206774582435689965763085066355681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (826627747432747206774582435689965763085066355681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (826627747432747206774582435689965763085066355681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (454330825083869881988512677674314205723149281 : Int) * 826627747432747206774582435689965763085066355681 = (454330825083869881988512677674314205723149281 : Int) * 826627747432747206774582435689965763085066355681 := rfl
  have hBridge19 : (q11EdgeS002G019082E2LogP1 * (q11EdgeS002G019082E2LogY ^ 2)) = q11EdgeS002G019082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 1 q11EdgeS002G019082E2LogP1 q11EdgeS002G019082E2LogP2 q11EdgeS002G019082E2LogP1_exact hBridge19
theorem q11EdgeS002G019082E2LogP3_exact : (q11EdgeS002G019082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082E2LogP3 := by
  have hBridge1 : q11EdgeS002G019082E2LogP3 = N3.frac (9684078589601573202437903686780414430864359992023440102286531374929) (751562268722477434602296829621670013981880664177978525851120705934339921) := rfl
  have hBridge2 : q11EdgeS002G019082E2LogP2 = N3.frac (454330825083869881988512677674314205723149281) (826627747432747206774582435689965763085066355681) := rfl
  have hBridge3 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt4 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge8 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge10 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge9.trans hBridge8
  have hInt11 : (826627747432747206774582435689965763085066355681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (751562268722477434602296829621670013981880664177978525851120705934339921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454330825083869881988512677674314205723149281 : Int) * (21315037534188624599409 : Int) * (751562268722477434602296829621670013981880664177978525851120705934339921 : Int) = (9684078589601573202437903686780414430864359992023440102286531374929 : Int) * 826627747432747206774582435689965763085066355681 * 909190710155326656797041 := rfl
  have hBridge15 : (q11EdgeS002G019082E2LogP2 * (q11EdgeS002G019082E2LogY ^ 2)) = N3.frac (9684078589601573202437903686780414430864359992023440102286531374929) (751562268722477434602296829621670013981880664177978525851120705934339921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751562268722477434602296829621670013981880664177978525851120705934339921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (751562268722477434602296829621670013981880664177978525851120705934339921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9684078589601573202437903686780414430864359992023440102286531374929 : Int) * 751562268722477434602296829621670013981880664177978525851120705934339921 = (9684078589601573202437903686780414430864359992023440102286531374929 : Int) * 751562268722477434602296829621670013981880664177978525851120705934339921 := rfl
  have hBridge19 : (q11EdgeS002G019082E2LogP2 * (q11EdgeS002G019082E2LogY ^ 2)) = q11EdgeS002G019082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 2 q11EdgeS002G019082E2LogP2 q11EdgeS002G019082E2LogP3 q11EdgeS002G019082E2LogP2_exact hBridge19
theorem q11EdgeS002G019082E2LogP4_exact : (q11EdgeS002G019082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082E2LogP4 := by
  have hBridge1 : q11EdgeS002G019082E2LogP4 = N3.frac (206416498621389970360021367846227552055065761173836359017148803303912164550618092610816961) (683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761) := rfl
  have hBridge2 : q11EdgeS002G019082E2LogP3 = N3.frac (9684078589601573202437903686780414430864359992023440102286531374929) (751562268722477434602296829621670013981880664177978525851120705934339921) := rfl
  have hBridge3 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt4 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge8 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge10 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge9.trans hBridge8
  have hInt11 : (751562268722477434602296829621670013981880664177978525851120705934339921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9684078589601573202437903686780414430864359992023440102286531374929 : Int) * (21315037534188624599409 : Int) * (683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761 : Int) = (206416498621389970360021367846227552055065761173836359017148803303912164550618092610816961 : Int) * 751562268722477434602296829621670013981880664177978525851120705934339921 * 909190710155326656797041 := rfl
  have hBridge15 : (q11EdgeS002G019082E2LogP3 * (q11EdgeS002G019082E2LogY ^ 2)) = N3.frac (206416498621389970360021367846227552055065761173836359017148803303912164550618092610816961) (683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206416498621389970360021367846227552055065761173836359017148803303912164550618092610816961 : Int) * 683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761 = (206416498621389970360021367846227552055065761173836359017148803303912164550618092610816961 : Int) * 683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761 := rfl
  have hBridge19 : (q11EdgeS002G019082E2LogP3 * (q11EdgeS002G019082E2LogY ^ 2)) = q11EdgeS002G019082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 3 q11EdgeS002G019082E2LogP3 q11EdgeS002G019082E2LogP4 q11EdgeS002G019082E2LogP3_exact hBridge19
theorem q11EdgeS002G019082E2LogP5_exact : (q11EdgeS002G019082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082E2LogP5 := by
  have hBridge1 : q11EdgeS002G019082E2LogP5 = N3.frac (4399775415790721702838871032602290426377340439376847365134992640917399794420153054619934006340877186208847776049) (621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201) := rfl
  have hBridge2 : q11EdgeS002G019082E2LogP4 = N3.frac (206416498621389970360021367846227552055065761173836359017148803303912164550618092610816961) (683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761) := rfl
  have hBridge3 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt4 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge8 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge10 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge9.trans hBridge8
  have hInt11 : (683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206416498621389970360021367846227552055065761173836359017148803303912164550618092610816961 : Int) * (21315037534188624599409 : Int) * (621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201 : Int) = (4399775415790721702838871032602290426377340439376847365134992640917399794420153054619934006340877186208847776049 : Int) * 683313432825737706300502576331540784815281023985012120055290328641488041483377384074846400973761 * 909190710155326656797041 := rfl
  have hBridge15 : (q11EdgeS002G019082E2LogP4 * (q11EdgeS002G019082E2LogY ^ 2)) = N3.frac (4399775415790721702838871032602290426377340439376847365134992640917399794420153054619934006340877186208847776049) (621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4399775415790721702838871032602290426377340439376847365134992640917399794420153054619934006340877186208847776049 : Int) * 621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201 = (4399775415790721702838871032602290426377340439376847365134992640917399794420153054619934006340877186208847776049 : Int) * 621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201 := rfl
  have hBridge19 : (q11EdgeS002G019082E2LogP4 * (q11EdgeS002G019082E2LogY ^ 2)) = q11EdgeS002G019082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 4 q11EdgeS002G019082E2LogP4 q11EdgeS002G019082E2LogP5 q11EdgeS002G019082E2LogP4_exact hBridge19
theorem q11EdgeS002G019082E2LogP6_exact : (q11EdgeS002G019082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082E2LogP6 := by
  have hBridge1 : q11EdgeS002G019082E2LogP6 = N3.frac (93781378129579595260252021708280142519200296322904854805893645001806085951850653643729045773122943971217961934527172234334703169755041) (564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241) := rfl
  have hBridge2 : q11EdgeS002G019082E2LogP5 = N3.frac (4399775415790721702838871032602290426377340439376847365134992640917399794420153054619934006340877186208847776049) (621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201) := rfl
  have hBridge3 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hInt4 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge8 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge10 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge9.trans hBridge8
  have hInt11 : (621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4399775415790721702838871032602290426377340439376847365134992640917399794420153054619934006340877186208847776049 : Int) * (21315037534188624599409 : Int) * (564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241 : Int) = (93781378129579595260252021708280142519200296322904854805893645001806085951850653643729045773122943971217961934527172234334703169755041 : Int) * 621262225249506562530456701197328765008584424421300976617478782519384674930793356203294851168604593717599090151743441201 * 909190710155326656797041 := rfl
  have hBridge15 : (q11EdgeS002G019082E2LogP5 * (q11EdgeS002G019082E2LogY ^ 2)) = N3.frac (93781378129579595260252021708280142519200296322904854805893645001806085951850653643729045773122943971217961934527172234334703169755041) (564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93781378129579595260252021708280142519200296322904854805893645001806085951850653643729045773122943971217961934527172234334703169755041 : Int) * 564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241 = (93781378129579595260252021708280142519200296322904854805893645001806085951850653643729045773122943971217961934527172234334703169755041 : Int) * 564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241 := rfl
  have hBridge19 : (q11EdgeS002G019082E2LogP5 * (q11EdgeS002G019082E2LogY ^ 2)) = q11EdgeS002G019082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2LogY ^ 2) 5 q11EdgeS002G019082E2LogP5 q11EdgeS002G019082E2LogP6 q11EdgeS002G019082E2LogP5_exact hBridge19
def q11EdgeS002G019082E2LogPositive : QI := ⟨((-931808687233 : Rat) / 549755813888), ((-1863617374349 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082E2LogPositive_exact : logPos q11EdgeS002G019082E2LogArgument q11EdgeS002G019082E2LogK = q11EdgeS002G019082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082E2LogArgument q11EdgeS002G019082E2LogK q11EdgeS002G019082E2LogDown q11EdgeS002G019082E2LogUp q11EdgeS002G019082E2LogY q11EdgeS002G019082E2LogH0 q11EdgeS002G019082E2LogP6 q11EdgeS002G019082E2LogPositive
    q11EdgeS002G019082E2LogDown_exact q11EdgeS002G019082E2LogUp_exact q11EdgeS002G019082E2LogY_exact q11EdgeS002G019082E2LogH0_exact q11EdgeS002G019082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E2LogDown = N3.frac (403759110041) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G019082E2LogUp = N3.frac (807518220083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082E2LogY = N3.frac (-145996703847) (953514923929) := rfl
  have hBridge7 : q11EdgeS002G019082E2LogH0 = N3.frac (241081853382451969236941674802597768407806395662619934424745407563948534679541191645771259511335886124449309604038732623692) (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385) := rfl
  have hBridge8 : q11EdgeS002G019082E2LogP6 = N3.frac (93781378129579595260252021708280142519200296322904854805893645001806085951850653643729045773122943971217961934527172234334703169755041) (564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (403759110041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403759110040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (953514923929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953514923928 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-145996703847 : Int) * 1 < (0 : Int) * 953514923929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145996703846 rfl
  have hBridge16 : q11EdgeS002G019082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082E2LogY) = N3.frac (145996703847) (953514923929) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-145996703847) (953514923929))
  have hInt18 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-145996703847 : Int) * (241081853382451969236941674802597768407806395662619934424745407563948534679541191645771259511335886124449309604038732623692 : Int) * (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 : Int) = (-35197155951163715379387728268167048580497603070468027894328115576487107931558584406545137104780687305854542440224455681978378219743124 : Int) * 953514923929 * 239185956721060026574225829960971574528305003402200875997729331269963099848355442138268517699912768581275649708421224862385 := rfl
  have hBridge22 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0) = N3.frac (-35197155951163715379387728268167048580497603070468027894328115576487107931558584406545137104780687305854542440224455681978378219743124) (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35197155951163715379387728268167048580497603070468027894328115576487107931558584406545137104780687305854542440224455681978378219743124 : Int) * (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 : Int) = (-70394311902327430758775456536334097160995206140936055788656231152974215863117168813090274209561374611709084880448911363956756439486248 : Int) * 1 * 228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) = N3.frac (-70394311902327430758775456536334097160995206140936055788656231152974215863117168813090274209561374611709084880448911363956756439486248) (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (538588941751367312801386784010471250393062544668726007857483150741131821907226972366919822948848415674681263393151659225645203920681935440166800485186360889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145996703847 : Int) * (93781378129579595260252021708280142519200296322904854805893645001806085951850653643729045773122943971217961934527172234334703169755041 : Int) * (538588941751367312801386784010471250393062544668726007857483150741131821907226972366919822948848415674681263393151659225645203920681935440166800485186360889 : Int) = (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727 : Int) * 953514923929 * 564845843767277383179021410068859887617188041714957320184791486781440263507306395422436594210917053107032831469086676046562180415319697974286241 := rfl
  have hBridge32 : ((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) = N3.frac (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727) (538588941751367312801386784010471250393062544668726007857483150741131821907226972366919822948848415674681263393151659225645203920681935440166800485186360889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (953514923929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-145996703847 : Int) * (-145996703847 : Int) * (909190710155326656797041 : Int) = (21315037534188624599409 : Int) * 953514923929 * 953514923929 := rfl
  have hBridge37 : (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) = N3.frac (21315037534188624599409) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082E2LogY ^ 2) = (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogY) := pow_two q11EdgeS002G019082E2LogY
  have hBridge39 : (q11EdgeS002G019082E2LogY ^ 2) = N3.frac (21315037534188624599409) (909190710155326656797041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 909190710155326656797041 - (21315037534188624599409 : Int) * 1) * (909190710155326656797041 : Int) = (887875672621138032197632 : Int) * 1 * 909190710155326656797041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2)) = N3.frac (887875672621138032197632) (909190710155326656797041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (538588941751367312801386784010471250393062544668726007857483150741131821907226972366919822948848415674681263393151659225645203920681935440166800485186360889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (909190710155326656797041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (525962280061249440892276579251495807995643378150977645184117663792127967523229200087299527573822858208862692503322735855331922227624717786957875240897609728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (887875672621138032197632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727 : Int) * 909190710155326656797041 * (525962280061249440892276579251495807995643378150977645184117663792127967523229200087299527573822858208862692503322735855331922227624717786957875240897609728 : Int) = (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727 : Int) * 538588941751367312801386784010471250393062544668726007857483150741131821907226972366919822948848415674681263393151659225645203920681935440166800485186360889 * (887875672621138032197632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))) = N3.frac (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727) (525962280061249440892276579251495807995643378150977645184117663792127967523229200087299527573822858208862692503322735855331922227624717786957875240897609728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (525962280061249440892276579251495807995643378150977645184117663792127967523229200087299527573822858208862692503322735855331922227624717786957875240897609728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727 : Int) * (262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864 : Int) = (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727 : Int) * 1 * 525962280061249440892276579251495807995643378150977645184117663792127967523229200087299527573822858208862692503322735855331922227624717786957875240897609728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2)))) = N3.frac (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727) (262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G019082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G019082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G019082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G019082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((807518220083 : Int) * 549755813888 - (403759110041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G019082E2LogUp - q11EdgeS002G019082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (807518220082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (403759110041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (807518220082 : Int) = (1 : Int) * 1099511627776 * (403759110041 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082E2LogUp - q11EdgeS002G019082E2LogDown) / q11EdgeS002G019082E2LogDown) = N3.frac (1) (807518220082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-70394311902327430758775456536334097160995206140936055788656231152974215863117168813090274209561374611709084880448911363956756439486248 : Int) * 262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864 - (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727 : Int) * 228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665) * (14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520 : Int) = (-4464385502823129630753071778526615342568139181331783459281265368798283162962757629941926145553029550255558688812867241664730527054921333075213900464999004609 : Int) * 228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 * 262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) = N3.frac (-4464385502823129630753071778526615342568139181331783459281265368798283162962757629941926145553029550255558688812867241664730527054921333075213900464999004609) (14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1379390974205432856038818924848187896717089929499805950409244132450439367951278972854684544399273738932011036285531543352282320142715429224142224228352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4464385502823129630753071778526615342568139181331783459281265368798283162962757629941926145553029550255558688812867241664730527054921333075213900464999004609 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520) * (1379390974205432856038818924848187896717089929499805950409244132450439367951278972854684544399273738932011036285531543352282320142715429224142224228352000000000000000000000 : Int) = (-2337998908578546144415988201698737441290470935892855214311997293678481063606459982846323580262460831776294289676199946909514634783518241413052449621035290009594070663078897 : Int) * 14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) + ((q11EdgeS002G019082E2LogK : Rat) * L2.hi)) = N3.frac (-2337998908578546144415988201698737441290470935892855214311997293678481063606459982846323580262460831776294289676199946909514634783518241413052449621035290009594070663078897) (1379390974205432856038818924848187896717089929499805950409244132450439367951278972854684544399273738932011036285531543352282320142715429224142224228352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-70394311902327430758775456536334097160995206140936055788656231152974215863117168813090274209561374611709084880448911363956756439486248 : Int) * 262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864 + (13691772089147754959825139303926790995086638173529783169854589159508034910834566981596880944450537603286682880442082768670524943749378888412342727 : Int) * 228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665) * (14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520 : Int) = (-4464385501317034700946818732945850019136192171872253260192989220114278355416873789750123777577372646365999552451332124816101422501163589262782222739641304639 : Int) * 228067379327766637511165660727302699925288099376359654468152045282610906114541670846224266754407913583710832385505315255346036768510665 * 262981140030624720446138289625747903997821689075488822592058831896063983761614600043649763786911429104431346251661367927665961113812358893478937620448804864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) = N3.frac (-4464385501317034700946818732945850019136192171872253260192989220114278355416873789750123777577372646365999552451332124816101422501163589262782222739641304639) (14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (807518220082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2066280385954908517791086561345162102840027557021697891794747964897645586698400428914391001182875514391960577691625033717375408751382819877334509874954895360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4464385501317034700946818732945850019136192171872253260192989220114278355416873789750123777577372646365999552451332124816101422501163589262782222739641304639 : Int) * 807518220082 + (1 : Int) * 14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520) * (2066280385954908517791086561345162102840027557021697891794747964897645586698400428914391001182875514391960577691625033717375408751382819877334509874954895360 : Int) = (-637769357328446153854777378704054411948012441413987882152763128851657206214049855889515131245580634716339822947256407229293357843791680445974036838587877897 : Int) * 14463962701684359624537605929416134719880192899151885242563235754283519106888803002400737008280128600743724043841375236021627861259679739141341569124684267520 * 807518220082 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) + ((q11EdgeS002G019082E2LogUp - q11EdgeS002G019082E2LogDown) / q11EdgeS002G019082E2LogDown)) = N3.frac (-637769357328446153854777378704054411948012441413987882152763128851657206214049855889515131245580634716339822947256407229293357843791680445974036838587877897) (2066280385954908517791086561345162102840027557021697891794747964897645586698400428914391001182875514391960577691625033717375408751382819877334509874954895360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2066280385954908517791086561345162102840027557021697891794747964897645586698400428914391001182875514391960577691625033717375408751382819877334509874954895360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (197055853457918979434116989264026842388155704214257992915606304635777052564468424693526363485610534133144433755075934764611760020387918460591746318336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-637769357328446153854777378704054411948012441413987882152763128851657206214049855889515131245580634716339822947256407229293357843791680445974036838587877897 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2066280385954908517791086561345162102840027557021697891794747964897645586698400428914391001182875514391960577691625033717375408751382819877334509874954895360) * (197055853457918979434116989264026842388155704214257992915606304635777052564468424693526363485610534133144433755075934764611760020387918460591746318336000000000000000000000 : Int) = (-333999844061886507653819961450344493514535648038798263255153177663627121892282468516578383853437676813406456657361680535517388842331503659028870116926789743732976085905849 : Int) * 2066280385954908517791086561345162102840027557021697891794747964897645586698400428914391001182875514391960577691625033717375408751382819877334509874954895360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) + ((q11EdgeS002G019082E2LogUp - q11EdgeS002G019082E2LogDown) / q11EdgeS002G019082E2LogDown)) + ((q11EdgeS002G019082E2LogK : Rat) * L2.lo)) = N3.frac (-333999844061886507653819961450344493514535648038798263255153177663627121892282468516578383853437676813406456657361680535517388842331503659028870116926789743732976085905849) (197055853457918979434116989264026842388155704214257992915606304635777052564468424693526363485610534133144433755075934764611760020387918460591746318336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1379390974205432856038818924848187896717089929499805950409244132450439367951278972854684544399273738932011036285531543352282320142715429224142224228352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1863617374466 : Int) * 1379390974205432856038818924848187896717089929499805950409244132450439367951278972854684544399273738932011036285531543352282320142715429224142224228352000000000000000000000 ≤ (-2337998908578546144415988201698737441290470935892855214311997293678481063606459982846323580262460831776294289676199946909514634783518241413052449621035290009594070663078897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1118028085763517171783083280418982445266025341685872034770336740356415989794218190453436091901294392685876332880016900237903634229946081722061029271024708240154295615356928 rfl
  have hInt115 : (-2337998908578546144415988201698737441290470935892855214311997293678481063606459982846323580262460831776294289676199946909514634783518241413052449621035290009594070663078897 : Int) * 1099511627776 < ((-1863617374466 : Int)+1) * 1379390974205432856038818924848187896717089929499805950409244132450439367951278972854684544399273738932011036285531543352282320142715429224142224228352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261362888441915684255735644429205451451064587813933915638907392094023378157060782401248452497979346246134703405514643114378685912769347502081194957327291759845704384643071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) + ((q11EdgeS002G019082E2LogK : Rat) * L2.hi))) = N3.frac (-1863617374466) 1099511627776 := root129_rdn_cert (-1863617374466 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (197055853457918979434116989264026842388155704214257992915606304635777052564468424693526363485610534133144433755075934764611760020387918460591746318336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1863617374349 : Int)-1) * 197055853457918979434116989264026842388155704214257992915606304635777052564468424693526363485610534133144433755075934764611760020387918460591746318336000000000000000000000 < (-333999844061886507653819961450344493514535648038798263255153177663627121892282468516578383853437676813406456657361680535517388842331503659028870116926789743732976085905849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130334956217283824242999059210651534832610156327883790479482392091117440179734088968602181435337165107991271724033917942583266845351159418357539327653569096778754530738175 rfl
  have hInt119 : (-333999844061886507653819961450344493514535648038798263255153177663627121892282468516578383853437676813406456657361680535517388842331503659028870116926789743732976085905849 : Int) * 1099511627776 ≤ (-1863617374349 : Int) * 197055853457918979434116989264026842388155704214257992915606304635777052564468424693526363485610534133144433755075934764611760020387918460591746318336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66720897240635155191117930053375307555545547886374202436123912544659612384734335724924182050273369025153162031042016822028493175036759042234206990682430903221245469261824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) + ((q11EdgeS002G019082E2LogUp - q11EdgeS002G019082E2LogDown) / q11EdgeS002G019082E2LogDown)) + ((q11EdgeS002G019082E2LogK : Rat) * L2.lo))) = N3.frac (-1863617374349) 1099511627776 := root129_rup_cert (-1863617374349 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082E2LogPositive.lo = N3.frac (-931808687233) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G019082E2LogPositive.hi = N3.frac (-1863617374349) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1863617374466 : Int) * 549755813888 = (-931808687233 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) + ((q11EdgeS002G019082E2LogK : Rat) * L2.hi))) = q11EdgeS002G019082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1863617374349 : Int) * 1099511627776 = (-1863617374349 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082E2LogY * q11EdgeS002G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E2LogY) * q11EdgeS002G019082E2LogP6) / ((1 : Rat) - (q11EdgeS002G019082E2LogY ^ 2))))) + ((q11EdgeS002G019082E2LogUp - q11EdgeS002G019082E2LogDown) / q11EdgeS002G019082E2LogDown)) + ((q11EdgeS002G019082E2LogK : Rat) * L2.lo))) = q11EdgeS002G019082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082E2LogValue : QI := ⟨((-931808687233 : Rat) / 549755813888), ((-1863617374349 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082E2LogValue_exact : logI q11EdgeS002G019082E2LogArgument = q11EdgeS002G019082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082E2LogArgument q11EdgeS002G019082E2LogK q11EdgeS002G019082E2LogPositive q11EdgeS002G019082E2LogValue q11EdgeS002G019082E2LogK_exact q11EdgeS002G019082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E2LogArgument = N3.frac (290252635978072647928813368472477177399841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (290252635978072647928813368472477177399841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290252635978072647928813368472477177399840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082E2LogPositive.lo = N3.frac (-931808687233) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G019082E2LogPositive.hi = N3.frac (-1863617374349) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082E2LogValue.lo = N3.frac (-931808687233) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G019082E2LogValue.hi = N3.frac (-1863617374349) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-931808687233 : Int) * 549755813888 = (-931808687233 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G019082E2LogPositive.lo = q11EdgeS002G019082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1863617374349 : Int) * 1099511627776 = (-1863617374349 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082E2LogPositive.hi = q11EdgeS002G019082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082E2AtanMagnitude : Rat := ((492285396798687640721 : Rat) / 218878331675000000000)
def q11EdgeS002G019082E2AtanReduced : Rat := ((218878331675000000000 : Rat) / 492285396798687640721)
def q11EdgeS002G019082E2AtanRatio : Rat := ((-54528733448687640721 : Rat) / 1203449125272375281442)
def q11EdgeS002G019082E2AtanDown : Rat := ((-49819286263 : Rat) / 1099511627776)
def q11EdgeS002G019082E2AtanUp : Rat := ((-24909643131 : Rat) / 549755813888)
def q11EdgeS002G019082E2AtanIndex : Nat := 2
theorem q11EdgeS002G019082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082E2AtanArgument = q11EdgeS002G019082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082E2AtanArgument = N3.frac (492285396798687640721) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (492285396798687640721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492285396798687640721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082E2AtanMagnitude = N3.frac (492285396798687640721) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (492285396798687640721 : Int) * 218878331675000000000 = (492285396798687640721 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082E2AtanArgument = q11EdgeS002G019082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082E2AtanMagnitude = q11EdgeS002G019082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G019082E2AtanMagnitude = N3.frac (492285396798687640721) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (492285396798687640721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273407065123687640720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (492285396798687640721 : Int) = (218878331675000000000 : Int) * 1 * (492285396798687640721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082E2AtanMagnitude) = N3.frac (218878331675000000000) (492285396798687640721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082E2AtanReduced = N3.frac (218878331675000000000) (492285396798687640721) := rfl
  have hInt14 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 492285396798687640721 = (218878331675000000000 : Int) * 492285396798687640721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082E2AtanMagnitude) = q11EdgeS002G019082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082E2AtanIndex_exact : atIdx q11EdgeS002G019082E2AtanReduced = q11EdgeS002G019082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G019082E2AtanReduced = N3.frac (218878331675000000000) (492285396798687640721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (492285396798687640721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492285396798687640720 rfl
  have hInt12 : (1 : Int) * 492285396798687640721 ≤ (218878331675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258741256601312359279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G019082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (492285396798687640721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492285396798687640720 rfl
  have hInt24 : (3 : Int) * 492285396798687640721 ≤ (218878331675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274170463003937077837 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G019082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (492285396798687640721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492285396798687640720 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (218878331675000000000 : Int) * 8 < (5 : Int) * 492285396798687640721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710400330593438203604 rfl
  have hBridge37 : q11EdgeS002G019082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G019082E2AtanIndex]
theorem q11EdgeS002G019082E2AtanRatio_exact : (q11EdgeS002G019082E2AtanReduced - (q11EdgeS002G019082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082E2AtanReduced * ((q11EdgeS002G019082E2AtanIndex : Rat) / 4)) = q11EdgeS002G019082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G019082E2AtanReduced = N3.frac (218878331675000000000) (492285396798687640721) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G019082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G019082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G019082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (984570793597375281442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 2 - (1 : Int) * 492285396798687640721) * (984570793597375281442 : Int) = (-54528733448687640721 : Int) * 492285396798687640721 * 2 := rfl
  have hBridge16 : (q11EdgeS002G019082E2AtanReduced - ((q11EdgeS002G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-54528733448687640721) (984570793597375281442) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (1 : Int) * (492285396798687640721 : Int) = (109439165837500000000 : Int) * 492285396798687640721 * 2 := rfl
  have hBridge22 : (q11EdgeS002G019082E2AtanReduced * ((q11EdgeS002G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (109439165837500000000) (492285396798687640721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 492285396798687640721 + (109439165837500000000 : Int) * 1) * (492285396798687640721 : Int) = (601724562636187640721 : Int) * 1 * 492285396798687640721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082E2AtanReduced * ((q11EdgeS002G019082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (601724562636187640721) (492285396798687640721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984570793597375281442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (492285396798687640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1203449125272375281442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601724562636187640721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-54528733448687640721 : Int) * 492285396798687640721 * (1203449125272375281442 : Int) = (-54528733448687640721 : Int) * 984570793597375281442 * (601724562636187640721 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082E2AtanReduced - ((q11EdgeS002G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082E2AtanReduced * ((q11EdgeS002G019082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-54528733448687640721) (1203449125272375281442) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082E2AtanRatio = N3.frac (-54528733448687640721) (1203449125272375281442) := rfl
  have hInt35 : (1203449125272375281442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1203449125272375281442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-54528733448687640721 : Int) * 1203449125272375281442 = (-54528733448687640721 : Int) * 1203449125272375281442 := rfl
  have hBridge38 : ((q11EdgeS002G019082E2AtanReduced - ((q11EdgeS002G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082E2AtanReduced * ((q11EdgeS002G019082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082E2AtanDown_exact : rdn q11EdgeS002G019082E2AtanRatio = q11EdgeS002G019082E2AtanDown := by
  have hBridge1 : q11EdgeS002G019082E2AtanRatio = N3.frac (-54528733448687640721) (1203449125272375281442) := rfl
  have hInt2 : 0 < (1203449125272375281442 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-49819286263 : Int) * 1203449125272375281442 ≤ (-54528733448687640721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171245972004417164750 rfl
  have hInt4 : (-54528733448687640721 : Int) * 1099511627776 < ((-49819286263 : Int)+1) * 1203449125272375281442 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032203153267958116691 rfl
  have hBridge5 : (rdn q11EdgeS002G019082E2AtanRatio) = N3.frac (-49819286263) 1099511627776 := root129_rdn_cert (-49819286263 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49819286263 : Int) * 1099511627776 = (-49819286263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082E2AtanRatio) = q11EdgeS002G019082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082E2AtanUp_exact : rup q11EdgeS002G019082E2AtanRatio = q11EdgeS002G019082E2AtanUp := by
  have hBridge1 : q11EdgeS002G019082E2AtanRatio = N3.frac (-54528733448687640721) (1203449125272375281442) := rfl
  have hInt2 : 0 < (1203449125272375281442 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-49819286262 : Int)-1) * 1203449125272375281442 < (-54528733448687640721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171245972004417164749 rfl
  have hInt4 : (-54528733448687640721 : Int) * 1099511627776 ≤ (-49819286262 : Int) * 1203449125272375281442 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1032203153267958116692 rfl
  have hBridge5 : (rup q11EdgeS002G019082E2AtanRatio) = N3.frac (-49819286262) 1099511627776 := root129_rup_cert (-49819286262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082E2AtanUp = N3.frac (-24909643131) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49819286262 : Int) * 549755813888 = (-24909643131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082E2AtanRatio) = q11EdgeS002G019082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082E2AtanH0 : Rat := ((8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G019082E2AtanH1 : Rat := ((2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G019082E2AtanH2 : Rat := ((1222632319937544740430699100101540469799464910537477439243457882269753681013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G019082E2AtanH3 : Rat := ((144458011138964121303935252679005648373631626795679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G019082E2AtanH4 : Rat := ((13275846364207128257221415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082E2AtanP1 : Rat := ((2481961283754740505169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082E2AtanP2 : Rat := ((6160131814057479514652271973796757315718561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082E2AtanP3 : Rat := ((15289208665316520289181940711441066855437421073873286153369741809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082E2AtanP4 : Rat := ((37947223966563093369728783360936618969715075191166920556405389612532752691563759910721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082E2AtanP5 : Rat := ((94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082E2AtanP6 : Rat := ((233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082E2AtanH6_exact : hsum (-q11EdgeS002G019082E2AtanDown ^ 2) 6 0 = q11EdgeS002G019082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge8 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (-2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082E2AtanH5_exact : hsum (-q11EdgeS002G019082E2AtanDown ^ 2) 5 1 = q11EdgeS002G019082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge8 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (-2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2481961283754740505169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH6)) = q11EdgeS002G019082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E2AtanDown ^ 2) 5 0 q11EdgeS002G019082E2AtanH6 q11EdgeS002G019082E2AtanH5 q11EdgeS002G019082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fd26ea464dd92331 : q11EdgeS002G019082E2AtanH4 = N3.frac (13275846364207128257221415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanH4_exact : hsum (-q11EdgeS002G019082E2AtanDown ^ 2) 4 2 = q11EdgeS002G019082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge8 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (-2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E2AtanH4 = N3.frac (13275846364207128257221415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd26ea464dd92331
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2481961283754740505169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2481961283754740505169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH5) = N3.frac (-2481961283754740505169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2481961283754740505169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275846364207128257221415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH5)) = N3.frac (13275846364207128257221415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275846364207128257221415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275846364207128257221415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH5)) = q11EdgeS002G019082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E2AtanDown ^ 2) 4 1 q11EdgeS002G019082E2AtanH5 q11EdgeS002G019082E2AtanH4 q11EdgeS002G019082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6b532ba33ec7027 : q11EdgeS002G019082E2AtanH3 = N3.frac (144458011138964121303935252679005648373631626795679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanH3_exact : hsum (-q11EdgeS002G019082E2AtanDown ^ 2) 3 3 = q11EdgeS002G019082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge8 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (-2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E2AtanH3 = N3.frac (144458011138964121303935252679005648373631626795679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6b532ba33ec7027
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E2AtanH4 = N3.frac (13275846364207128257221415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd26ea464dd92331
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2481961283754740505169 : Int) * (13275846364207128257221415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32950136685038228318506537129481510329384994135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH4) = N3.frac (-32950136685038228318506537129481510329384994135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32950136685038228318506537129481510329384994135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144458011138964121303935252679005648373631626795679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH4)) = N3.frac (144458011138964121303935252679005648373631626795679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144458011138964121303935252679005648373631626795679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144458011138964121303935252679005648373631626795679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH4)) = q11EdgeS002G019082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E2AtanDown ^ 2) 3 2 q11EdgeS002G019082E2AtanH4 q11EdgeS002G019082E2AtanH3 q11EdgeS002G019082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e7f11446c4f13a2f : q11EdgeS002G019082E2AtanH2 = N3.frac (1222632319937544740430699100101540469799464910537477439243457882269753681013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanH2_exact : hsum (-q11EdgeS002G019082E2AtanDown ^ 2) 2 4 = q11EdgeS002G019082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge8 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (-2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E2AtanH2 = N3.frac (1222632319937544740430699100101540469799464910537477439243457882269753681013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7f11446c4f13a2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E2AtanH3 = N3.frac (144458011138964121303935252679005648373631626795679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6b532ba33ec7027
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2481961283754740505169 : Int) * (144458011138964121303935252679005648373631626795679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-358539190775119994105213582660412333796285999465299746963043045206364751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH3) = N3.frac (-358539190775119994105213582660412333796285999465299746963043045206364751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-358539190775119994105213582660412333796285999465299746963043045206364751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222632319937544740430699100101540469799464910537477439243457882269753681013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH3)) = N3.frac (1222632319937544740430699100101540469799464910537477439243457882269753681013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222632319937544740430699100101540469799464910537477439243457882269753681013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222632319937544740430699100101540469799464910537477439243457882269753681013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH3)) = q11EdgeS002G019082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E2AtanDown ^ 2) 2 3 q11EdgeS002G019082E2AtanH3 q11EdgeS002G019082E2AtanH2 q11EdgeS002G019082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7c005e03d1fccf16 : q11EdgeS002G019082E2AtanH1 = N3.frac (2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanH1_exact : hsum (-q11EdgeS002G019082E2AtanDown ^ 2) 1 5 = q11EdgeS002G019082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge8 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (-2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E2AtanH1 = N3.frac (2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c005e03d1fccf16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E2AtanH2 = N3.frac (1222632319937544740430699100101540469799464910537477439243457882269753681013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7f11446c4f13a2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2481961283754740505169 : Int) * (1222632319937544740430699100101540469799464910537477439243457882269753681013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3034526082352225158614888858997169632146373035442623459393192388636248705463647041215948903656197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH2) = N3.frac (-3034526082352225158614888858997169632146373035442623459393192388636248705463647041215948903656197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3034526082352225158614888858997169632146373035442623459393192388636248705463647041215948903656197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH2)) = N3.frac (2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH2)) = q11EdgeS002G019082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E2AtanDown ^ 2) 1 4 q11EdgeS002G019082E2AtanH2 q11EdgeS002G019082E2AtanH1 q11EdgeS002G019082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c9dc7b79ccaa1c76 : q11EdgeS002G019082E2AtanH0 = N3.frac (8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanH0_exact : hsum (-q11EdgeS002G019082E2AtanDown ^ 2) 0 6 = q11EdgeS002G019082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge8 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (-2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E2AtanH0 = N3.frac (8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9dc7b79ccaa1c76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E2AtanH1 = N3.frac (2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c005e03d1fccf16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2481961283754740505169 : Int) * (2464030500406298920007635181766835522733977350286491325829439864646027534571176188235305261508089083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6115628303999253313412138492170134999278556672408776677979838135761248861932853111782880880844485423032512294283273970027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH1) = N3.frac (-6115628303999253313412138492170134999278556672408776677979838135761248861932853111782880880844485423032512294283273970027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6115628303999253313412138492170134999278556672408776677979838135761248861932853111782880880844485423032512294283273970027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH1)) = N3.frac (8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082E2AtanDown ^ 2)) * q11EdgeS002G019082E2AtanH1)) = q11EdgeS002G019082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E2AtanDown ^ 2) 0 5 q11EdgeS002G019082E2AtanH1 q11EdgeS002G019082E2AtanH0 q11EdgeS002G019082E2AtanH1_exact hBridge33
theorem q11EdgeS002G019082E2AtanP0_exact : (q11EdgeS002G019082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ace651af15860ec9 : q11EdgeS002G019082E2AtanP1 = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanP1_exact : (q11EdgeS002G019082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G019082E2AtanP1 = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ace651af15860ec9
  have hBridge2 : q11EdgeS002G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge10 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2481961283754740505169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E2AtanP0 * (q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2481961283754740505169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2481961283754740505169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E2AtanP0 * (q11EdgeS002G019082E2AtanDown ^ 2)) = q11EdgeS002G019082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2AtanDown ^ 2) 0 q11EdgeS002G019082E2AtanP0 q11EdgeS002G019082E2AtanP1 q11EdgeS002G019082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7761d973e06558a8 : q11EdgeS002G019082E2AtanP2 = N3.frac (6160131814057479514652271973796757315718561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanP2_exact : (q11EdgeS002G019082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G019082E2AtanP2 = N3.frac (6160131814057479514652271973796757315718561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7761d973e06558a8
  have hBridge2 : q11EdgeS002G019082E2AtanP1 = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ace651af15860ec9
  have hBridge3 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge10 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2481961283754740505169 : Int) * (2481961283754740505169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6160131814057479514652271973796757315718561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E2AtanP1 * (q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (6160131814057479514652271973796757315718561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6160131814057479514652271973796757315718561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6160131814057479514652271973796757315718561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E2AtanP1 * (q11EdgeS002G019082E2AtanDown ^ 2)) = q11EdgeS002G019082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2AtanDown ^ 2) 1 q11EdgeS002G019082E2AtanP1 q11EdgeS002G019082E2AtanP2 q11EdgeS002G019082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78bbbf7685a3804b : q11EdgeS002G019082E2AtanP3 = N3.frac (15289208665316520289181940711441066855437421073873286153369741809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanP3_exact : (q11EdgeS002G019082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G019082E2AtanP3 = N3.frac (15289208665316520289181940711441066855437421073873286153369741809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78bbbf7685a3804b
  have hBridge2 : q11EdgeS002G019082E2AtanP2 = N3.frac (6160131814057479514652271973796757315718561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7761d973e06558a8
  have hBridge3 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge10 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6160131814057479514652271973796757315718561 : Int) * (2481961283754740505169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15289208665316520289181940711441066855437421073873286153369741809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E2AtanP2 * (q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (15289208665316520289181940711441066855437421073873286153369741809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15289208665316520289181940711441066855437421073873286153369741809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15289208665316520289181940711441066855437421073873286153369741809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E2AtanP2 * (q11EdgeS002G019082E2AtanDown ^ 2)) = q11EdgeS002G019082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2AtanDown ^ 2) 2 q11EdgeS002G019082E2AtanP2 q11EdgeS002G019082E2AtanP3 q11EdgeS002G019082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8a08608f0e24c199 : q11EdgeS002G019082E2AtanP4 = N3.frac (37947223966563093369728783360936618969715075191166920556405389612532752691563759910721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanP4_exact : (q11EdgeS002G019082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G019082E2AtanP4 = N3.frac (37947223966563093369728783360936618969715075191166920556405389612532752691563759910721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a08608f0e24c199
  have hBridge2 : q11EdgeS002G019082E2AtanP3 = N3.frac (15289208665316520289181940711441066855437421073873286153369741809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78bbbf7685a3804b
  have hBridge3 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge10 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15289208665316520289181940711441066855437421073873286153369741809 : Int) * (2481961283754740505169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37947223966563093369728783360936618969715075191166920556405389612532752691563759910721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E2AtanP3 * (q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (37947223966563093369728783360936618969715075191166920556405389612532752691563759910721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37947223966563093369728783360936618969715075191166920556405389612532752691563759910721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37947223966563093369728783360936618969715075191166920556405389612532752691563759910721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E2AtanP3 * (q11EdgeS002G019082E2AtanDown ^ 2)) = q11EdgeS002G019082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2AtanDown ^ 2) 3 q11EdgeS002G019082E2AtanP3 q11EdgeS002G019082E2AtanP4 q11EdgeS002G019082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_292d5d403b2d1a0d : q11EdgeS002G019082E2AtanP5 = N3.frac (94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanP5_exact : (q11EdgeS002G019082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G019082E2AtanP5 = N3.frac (94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_292d5d403b2d1a0d
  have hBridge2 : q11EdgeS002G019082E2AtanP4 = N3.frac (37947223966563093369728783360936618969715075191166920556405389612532752691563759910721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a08608f0e24c199
  have hBridge3 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge10 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37947223966563093369728783360936618969715075191166920556405389612532752691563759910721 : Int) * (2481961283754740505169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E2AtanP4 * (q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E2AtanP4 * (q11EdgeS002G019082E2AtanDown ^ 2)) = q11EdgeS002G019082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2AtanDown ^ 2) 4 q11EdgeS002G019082E2AtanP4 q11EdgeS002G019082E2AtanP5 q11EdgeS002G019082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fe93466abfe35144 : q11EdgeS002G019082E2AtanP6 = N3.frac (233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanP6_exact : (q11EdgeS002G019082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G019082E2AtanP6 = N3.frac (233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe93466abfe35144
  have hBridge2 : q11EdgeS002G019082E2AtanP5 = N3.frac (94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_292d5d403b2d1a0d
  have hBridge3 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819286263 : Int) * (-49819286263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2481961283754740505169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E2AtanDown ^ 2) = (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanDown) := pow_two q11EdgeS002G019082E2AtanDown
  have hBridge10 : (q11EdgeS002G019082E2AtanDown ^ 2) = N3.frac (2481961283754740505169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94183540710979591306665857567119719346109231628103744573111135538180158064792527764306035214633597879016849 : Int) * (2481961283754740505169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E2AtanP5 * (q11EdgeS002G019082E2AtanDown ^ 2)) = N3.frac (233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E2AtanP5 * (q11EdgeS002G019082E2AtanDown ^ 2)) = q11EdgeS002G019082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E2AtanDown ^ 2) 5 q11EdgeS002G019082E2AtanP5 q11EdgeS002G019082E2AtanP6 q11EdgeS002G019082E2AtanP5_exact hBridge19
def q11EdgeS002G019082E2AtanSeries : QI := ⟨((-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767 : Rat) / (45045 * 2 ^ 520)), ((-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082E2AtanShifted : QI := ⟨((6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G019082E2AtanPositive : QI := ⟨((3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901 : Rat) / (859165191650390625 * 2 ^ 520)), ((16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G019082E2AtanValue : QI := ⟨((316777030897 : Rat) / 274877906944), ((633554061795 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1f04c2ea52f76509 : q11EdgeS002G019082E2AtanSeries.lo = N3.frac (-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c21c0297c7f3d41 : q11EdgeS002G019082E2AtanSeries.hi = N3.frac (-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanSeries_exact : atser q11EdgeS002G019082E2AtanRatio = q11EdgeS002G019082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082E2AtanRatio q11EdgeS002G019082E2AtanDown q11EdgeS002G019082E2AtanUp q11EdgeS002G019082E2AtanH0 q11EdgeS002G019082E2AtanP6 q11EdgeS002G019082E2AtanSeries
    q11EdgeS002G019082E2AtanDown_exact q11EdgeS002G019082E2AtanUp_exact q11EdgeS002G019082E2AtanH0_exact q11EdgeS002G019082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E2AtanDown = N3.frac (-49819286263) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082E2AtanUp = N3.frac (-24909643131) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082E2AtanH0 = N3.frac (8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9dc7b79ccaa1c76
  have hBridge7 : q11EdgeS002G019082E2AtanP6 = N3.frac (233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe93466abfe35144
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-49819286263 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49819286262 rfl
  have hBridge11 : q11EdgeS002G019082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-49819286263 : Int) * (8941380199267139009844347792498266009553152015480850695280254832277582761426421886279938268234833100502371978591286790577813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-445453179733609581140449937747003238261051172973195908382929598500825947869176946164388676739159629941955518711949024097326597023482819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanH0) = N3.frac (-445453179733609581140449937747003238261051172973195908382929598500825947869176946164388676739159629941955518711949024097326597023482819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G019082E2AtanDown) = N3.frac (49819286263) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-49819286263) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (49819286263 : Int) * (233759901611589771721117852467225867380161727893416532571432653778578961285700580523463910603963980151318802327106450559322592481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11645751455198505875897192494424526312490750969158830189273066874620793889641511749603730950728322749699401470108426824888748698174230388503 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G019082E2AtanDown) * q11EdgeS002G019082E2AtanP6) = N3.frac (11645751455198505875897192494424526312490750969158830189273066874620793889641511749603730950728322749699401470108426824888748698174230388503) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11645751455198505875897192494424526312490750969158830189273066874620793889641511749603730950728322749699401470108426824888748698174230388503 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11645751455198505875897192494424526312490750969158830189273066874620793889641511749603730950728322749699401470108426824888748698174230388503 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G019082E2AtanDown) * q11EdgeS002G019082E2AtanP6) / (13 : Rat)) = N3.frac (11645751455198505875897192494424526312490750969158830189273066874620793889641511749603730950728322749699401470108426824888748698174230388503) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-445453179733609581140449937747003238261051172973195908382929598500825947869176946164388676739159629941955518711949024097326597023482819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11645751455198505875897192494424526312490750969158830189273066874620793889641511749603730950728322749699401470108426824888748698174230388503 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanH0) - (((-q11EdgeS002G019082E2AtanDown) * q11EdgeS002G019082E2AtanP6) / (13 : Rat))) = N3.frac (-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-445453179733609581140449937747003238261051172973195908382929598500825947869176946164388676739159629941955518711949024097326597023482819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11645751455198505875897192494424526312490750969158830189273066874620793889641511749603730950728322749699401470108426824888748698174230388503 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7000758055322156863820355783091239536315337688056783087660489367851322501947565634406822701551173789152612183565921590031263691205239458966996191948906323308977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanH0) + (((-q11EdgeS002G019082E2AtanDown) * q11EdgeS002G019082E2AtanP6) / (13 : Rat))) = N3.frac (-7000758055322156863820355783091239536315337688056783087660489367851322501947565634406822701551173789152612183565921590031263691205239458966996191948906323308977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-24909643131 : Int) * 1099511627776 - (-49819286263 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G019082E2AtanUp - q11EdgeS002G019082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7000758055322156863820355783091239536315337688056783087660489367851322501947565634406822701551173789152612183565921590031263691205239458966996191948906323308977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanH0) + (((-q11EdgeS002G019082E2AtanDown) * q11EdgeS002G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G019082E2AtanUp - q11EdgeS002G019082E2AtanDown)) = N3.frac (-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G019082E2AtanSeries.lo = N3.frac (-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f04c2ea52f76509
  have hBridge53 : q11EdgeS002G019082E2AtanSeries.hi = N3.frac (-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c21c0297c7f3d41
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanH0) - (((-q11EdgeS002G019082E2AtanDown) * q11EdgeS002G019082E2AtanP6) / (13 : Rat))) = q11EdgeS002G019082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G019082E2AtanDown * q11EdgeS002G019082E2AtanH0) + (((-q11EdgeS002G019082E2AtanDown) * q11EdgeS002G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G019082E2AtanUp - q11EdgeS002G019082E2AtanDown)) = q11EdgeS002G019082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e6ce27fb073d41de : q11EdgeS002G019082E2AtanShifted.lo = N3.frac (6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01c080f739add320 : q11EdgeS002G019082E2AtanShifted.hi = N3.frac (1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanShifted_exact : atanS q11EdgeS002G019082E2AtanReduced = q11EdgeS002G019082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082E2AtanReduced q11EdgeS002G019082E2AtanRatio q11EdgeS002G019082E2AtanIndex q11EdgeS002G019082E2AtanSeries q11EdgeS002G019082E2AtanShifted
    q11EdgeS002G019082E2AtanIndex_exact q11EdgeS002G019082E2AtanRatio_exact q11EdgeS002G019082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G019082E2AtanSeries.lo = N3.frac (-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f04c2ea52f76509
  have hBridge9 : q11EdgeS002G019082E2AtanSeries.hi = N3.frac (-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c21c0297c7f3d41
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7000758055322156944525413367616885256282881674418750433221393584122015713609919075528924356766850213906467672113198245448115879056637355446024670296322915634767 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G019082E2AtanSeries.lo) = N3.frac (6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7000758055181537700371371913028655489099304511814337484324145742360871776701240764431686359192854600740117187725027185918899929876914004902522651137284482331057 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G019082E2AtanSeries.hi) = N3.frac (1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G019082E2AtanShifted.lo = N3.frac (6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6ce27fb073d41de
  have hBridge21 : q11EdgeS002G019082E2AtanShifted.hi = N3.frac (1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01c080f739add320
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G019082E2AtanSeries.lo) = q11EdgeS002G019082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G019082E2AtanSeries.hi) = q11EdgeS002G019082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G019082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ebe6a777412dacf7 : q11EdgeS002G019082E2AtanPositive.lo = N3.frac (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1628518088dc639f : q11EdgeS002G019082E2AtanPositive.hi = N3.frac (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E2AtanPositive_exact : atanP q11EdgeS002G019082E2AtanMagnitude = q11EdgeS002G019082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082E2AtanMagnitude q11EdgeS002G019082E2AtanReduced q11EdgeS002G019082E2AtanShifted q11EdgeS002G019082E2AtanPositive
    q11EdgeS002G019082E2AtanReduced_exact q11EdgeS002G019082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E2AtanMagnitude = N3.frac (492285396798687640721) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (492285396798687640721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273407065123687640720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082E2AtanShifted.lo = N3.frac (6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6ce27fb073d41de
  have hBridge24 : q11EdgeS002G019082E2AtanShifted.hi = N3.frac (1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01c080f739add320
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1233766822512860332088607686826672089278007538293787967864472895353593295472134949983895371676482393894839794461441581238275363153587057761819730354842521850255166233988376531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082E2AtanShifted.hi) = N3.frac (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6168834112550891164274076541062326832756952724489748666948287757645211280504007697235003401625622826712941721149927111118469167170881953793931119889660411660068451013216319713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082E2AtanShifted.lo) = N3.frac (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082E2AtanPositive.lo = N3.frac (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebe6a777412dacf7
  have hBridge46 : q11EdgeS002G019082E2AtanPositive.hi = N3.frac (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1628518088dc639f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082E2AtanShifted.hi) = q11EdgeS002G019082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082E2AtanShifted.lo) = q11EdgeS002G019082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082E2AtanValue_exact : atanI q11EdgeS002G019082E2AtanArgument = q11EdgeS002G019082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082E2AtanArgument q11EdgeS002G019082E2AtanMagnitude q11EdgeS002G019082E2AtanPositive q11EdgeS002G019082E2AtanValue
    q11EdgeS002G019082E2AtanMagnitude_exact q11EdgeS002G019082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E2AtanArgument = N3.frac (492285396798687640721) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (492285396798687640721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492285396798687640721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082E2AtanPositive.lo = N3.frac (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebe6a777412dacf7
  have hBridge10 : q11EdgeS002G019082E2AtanPositive.hi = N3.frac (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1628518088dc639f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1267108123588 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2169766918684790148868324397104366525193941136430673576785237377259244985278480644467200062559872638487538922545358984269770509298877903178053723197179113914081172486331826176 rfl
  have hInt13 : (3398507773179239053905986038746407602107879024492597343713083569980930135364805380537825817863495076402495570738129037643770479938359361319601024040880466978441817712440825901 : Int) * 1099511627776 < ((1267108123588 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 779230679968844061826558200767617551038031682849523492060259816258561951902490662027137963616534416689694891185159883702433317123310247423689947308089724485918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G019082E2AtanPositive.lo) = N3.frac (1267108123588) 1099511627776 := root129_rdn_cert (1267108123588 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1267108123590 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10848843153236311419593145542166912328101558175777481045028748071753913802981397178525954725959410566996497792717644855549328002329725932397814237602519585405000089241839992831 rfl
  have hInt17 : (16992538865909605765772617026769412479439852154388977492845293889509410800401831385211547719503788807436093555502336159671190893632113113312477747749509236248460060481561413407 : Int) * 1099511627776 ≤ (1267108123590 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3896144840031859633881267447193008053058305920623504299198737895835120882923459353945735404922624708889671275934949484311691129781214820610904114923824606594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G019082E2AtanPositive.hi) = N3.frac (1267108123590) 1099511627776 := root129_rup_cert (1267108123590 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082E2AtanValue.lo = N3.frac (316777030897) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G019082E2AtanValue.hi = N3.frac (633554061795) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267108123588 : Int) * 274877906944 = (316777030897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082E2AtanPositive.lo) = q11EdgeS002G019082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1267108123590 : Int) * 549755813888 = (633554061795 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082E2AtanPositive.hi) = q11EdgeS002G019082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082E2 : EV := ⟨⟨((-71844623937 : Rat) / 137438953472), ((-574756991471 : Rat) / 1099511627776)⟩, ⟨((-931808687233 : Rat) / 1099511627776), ((-1863617374349 : Rat) / 2199023255552)⟩, ⟨((316777030897 : Rat) / 274877906944), ((633554061795 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G019082E2AtU_exact : edge q11EdgeS002G019082E2U q11EdgeS002G019082Y = q11EdgeS002G019082E2 := by
  refine q11Edge082_exact q11EdgeS002G019082E2U q11EdgeS002G019082Y q11EdgeS002G019082E2LogArgument q11EdgeS002G019082E2AtanArgument q11EdgeS002G019082E2LogValue q11EdgeS002G019082E2AtanValue q11EdgeS002G019082E2
    q11EdgeS002G019082E2LogArgument_exact q11EdgeS002G019082E2AtanArgument_exact q11EdgeS002G019082E2LogValue_exact q11EdgeS002G019082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E2U = N3.frac (492285396798687640721) (1257308437913362645000) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (1257308437913362645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257308437913362644999 rfl
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (492285396798687640721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492285396798687640721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082E2LogValue.lo = N3.frac (-931808687233) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G019082E2LogValue.hi = N3.frac (-1863617374349) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-931808687233 : Int) * (1099511627776 : Int) = (-931808687233 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.lo) = N3.frac (-931808687233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1863617374349 : Int) * (2199023255552 : Int) = (-1863617374349 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.hi) = N3.frac (-1863617374349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082E2AtanValue.lo = N3.frac (316777030897) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G019082E2AtanValue.hi = N3.frac (633554061795) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-931808687233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2031320315009 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2031320315009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (492285396798687640721 : Int) * (-2031320315009 : Int) * (1382425247186621194665742827520000 : Int) = (-999989327299440738507176735881489 : Int) * 1257308437913362645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.lo) - (1 : Rat))) = N3.frac (-999989327299440738507176735881489) (1382425247186621194665742827520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1080019724364547808332611584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (316777030897 : Int) * (1080019724364547808332611584 : Int) = (216673837611547777382734375 : Int) * 251461687582672529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082E2AtanValue.lo) = N3.frac (216673837611547777382734375) (1080019724364547808332611584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1080019724364547808332611584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1382425247186621194665742827520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-999989327299440738507176735881489 : Int) * 1080019724364547808332611584 + (216673837611547777382734375 : Int) * 1382425247186621194665742827520000) * (1382425247186621194665742827520000 : Int) = (-722646815156659583457276735881489 : Int) * 1382425247186621194665742827520000 * 1080019724364547808332611584 := rfl
  have hBridge57 : ((q11EdgeS002G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E2AtanValue.lo)) = N3.frac (-722646815156659583457276735881489) (1382425247186621194665742827520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1863617374349 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4062640629901 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4062640629901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (492285396798687640721 : Int) * (-4062640629901 : Int) * (2764850494373242389331485655040000 : Int) = (-1999978654541284085588907017798621 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1999978654541284085588907017798621) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (633554061795 : Int) * (2160039448729095616665223168 : Int) = (433347675223779549551953125 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082E2AtanValue.hi) = N3.frac (433347675223779549551953125) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (74725689037114659171121233920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1999978654541284085588907017798621 : Int) * 2160039448729095616665223168 + (433347675223779549551953125 : Int) * 2764850494373242389331485655040000) * (74725689037114659171121233920000 : Int) = (-39061990006887736815200189670233 : Int) * 2764850494373242389331485655040000 * 2160039448729095616665223168 := rfl
  have hBridge77 : ((q11EdgeS002G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E2AtanValue.hi)) = N3.frac (-39061990006887736815200189670233) (74725689037114659171121233920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1382425247186621194665742827520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-574756991496 : Int) * 1382425247186621194665742827520000 ≤ (-722646815156659583457276735881489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1055568853651245258283638153281536 rfl
  have hInt80 : (-722646815156659583457276735881489 : Int) * 1099511627776 < ((-574756991496 : Int)+1) * 1382425247186621194665742827520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326856393535375936382104674238463 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E2AtanValue.lo))) = N3.frac (-574756991496) 1099511627776 := root129_rdn_cert (-574756991496 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (74725689037114659171121233920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-574756991471 : Int)-1) * 74725689037114659171121233920000 < (-39061990006887736815200189670233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253095328870989213730647048191 rfl
  have hInt84 : (-39061990006887736815200189670233 : Int) * 1099511627776 ≤ (-574756991471 : Int) * 74725689037114659171121233920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73472593708243669957390586871808 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E2AtanValue.hi))) = N3.frac (-574756991471) 1099511627776 := root129_rup_cert (-574756991471 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082E2.g.lo = N3.frac (-71844623937) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-574756991496 : Int) * 137438953472 = (-71844623937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E2AtanValue.lo))) = q11EdgeS002G019082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082E2.g.hi = N3.frac (-574756991471) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-574756991471 : Int) * 1099511627776 = (-574756991471 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E2AtanValue.hi))) = q11EdgeS002G019082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082E2.l.lo = N3.frac (-931808687233) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-931808687233 : Int) * 1099511627776 = (-931808687233 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.lo) = q11EdgeS002G019082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082E2.l.hi = N3.frac (-1863617374349) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1863617374349 : Int) * 2199023255552 = (-1863617374349 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E2LogValue.hi) = q11EdgeS002G019082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082E2.a.lo = N3.frac (316777030897) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (316777030897 : Int) * 274877906944 = (316777030897 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G019082E2AtanValue.lo = q11EdgeS002G019082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082E2.a.hi = N3.frac (633554061795) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (633554061795 : Int) * 549755813888 = (633554061795 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G019082E2AtanValue.hi = q11EdgeS002G019082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082E2_exact : edge (q11EdgeS002G019082X - 2) q11EdgeS002G019082Y = q11EdgeS002G019082E2 := by
  rw [q11EdgeS002G019082E2U_exact]
  exact q11EdgeS002G019082E2AtU_exact

end Li2Lean.P0.Q11Data
end
