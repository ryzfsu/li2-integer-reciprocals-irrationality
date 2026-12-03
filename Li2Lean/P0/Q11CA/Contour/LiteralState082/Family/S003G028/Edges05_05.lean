/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G028.Coordinates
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
def q11EdgeS003G028082P05U : Rat := ((149939808770414501533 : Rat) / 103121528706189522500)
def q11EdgeS003G028082P05LogArgument : Rat := ((24118907122921316968310955500340859350089 : Rat) / 10634049682701469734284401688778006250000)
def q11EdgeS003G028082P05AtanArgument : Rat := ((149939808770414501533 : Rat) / 40459373065000000000)
theorem q11EdgeS003G028082P05U_exact : q11EdgeS003G028082X - pinnedEdge 5 = q11EdgeS003G028082P05U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (28 : Int) * 206243057412379045000) * (103121528706189522500 : Int) = (149939808770414501533 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 5) = N3.frac (149939808770414501533) (103121528706189522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P05U = N3.frac (149939808770414501533) (103121528706189522500) := rfl
  have hInt9 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (149939808770414501533 : Int) * 103121528706189522500 = (149939808770414501533 : Int) * 103121528706189522500 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 5) = q11EdgeS003G028082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P05LogArgument_exact : q11EdgeS003G028082P05U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P05LogArgument := by
  have hBridge1 : q11EdgeS003G028082P05U = N3.frac (149939808770414501533) (103121528706189522500) := rfl
  have hInt2 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149939808770414501533 : Int) * (149939808770414501533 : Int) * (10634049682701469734284401688778006250000 : Int) = (22481946254108469474085955500340859350089 : Int) * 103121528706189522500 * 103121528706189522500 := rfl
  have hBridge6 : (q11EdgeS003G028082P05U * q11EdgeS003G028082P05U) = N3.frac (22481946254108469474085955500340859350089) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05U ^ 2) = (q11EdgeS003G028082P05U * q11EdgeS003G028082P05U) := pow_two q11EdgeS003G028082P05U
  have hBridge8 : (q11EdgeS003G028082P05U ^ 2) = N3.frac (22481946254108469474085955500340859350089) (10634049682701469734284401688778006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt10 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16183749226000000 : Int) * (16183749226000000 : Int) * (1701447949232235157485504270204481 : Int) = (261913739010055599076000000000000 : Int) * 41248611482475809 * 41248611482475809 := rfl
  have hBridge14 : (q11EdgeS003G028082Y * q11EdgeS003G028082Y) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G028082Y ^ 2) = (q11EdgeS003G028082Y * q11EdgeS003G028082Y) := pow_two q11EdgeS003G028082Y
  have hBridge16 : (q11EdgeS003G028082Y ^ 2) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := hBridge15.trans hBridge14
  have hInt17 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22481946254108469474085955500340859350089 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 10634049682701469734284401688778006250000) * (10634049682701469734284401688778006250000 : Int) = (24118907122921316968310955500340859350089 : Int) * 10634049682701469734284401688778006250000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P05U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (24118907122921316968310955500340859350089) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P05LogArgument = N3.frac (24118907122921316968310955500340859350089) (10634049682701469734284401688778006250000) := rfl
  have hInt23 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24118907122921316968310955500340859350089 : Int) * 10634049682701469734284401688778006250000 = (24118907122921316968310955500340859350089 : Int) * 10634049682701469734284401688778006250000 := rfl
  have hBridge26 : ((q11EdgeS003G028082P05U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P05AtanArgument_exact : q11EdgeS003G028082P05U / q11EdgeS003G028082Y = q11EdgeS003G028082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P05U = N3.frac (149939808770414501533) (103121528706189522500) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (149939808770414501533 : Int) * 41248611482475809 * (40459373065000000000 : Int) = (149939808770414501533 : Int) * 103121528706189522500 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P05U / q11EdgeS003G028082Y) = N3.frac (149939808770414501533) (40459373065000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P05AtanArgument = N3.frac (149939808770414501533) (40459373065000000000) := rfl
  have hInt10 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (149939808770414501533 : Int) * 40459373065000000000 = (149939808770414501533 : Int) * 40459373065000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P05U / q11EdgeS003G028082Y) = q11EdgeS003G028082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P05LogK : Int := 1
def q11EdgeS003G028082P05LogDown : Rat := ((311722951535 : Rat) / 274877906944)
def q11EdgeS003G028082P05LogUp : Rat := ((1246891806141 : Rat) / 1099511627776)
def q11EdgeS003G028082P05LogY : Rat := ((36845044591 : Rat) / 586600858479)
theorem q11EdgeS003G028082P05LogK_exact : logRed q11EdgeS003G028082P05LogArgument = q11EdgeS003G028082P05LogK := by
  have hBridge1 : q11EdgeS003G028082P05LogArgument = N3.frac (24118907122921316968310955500340859350089) (10634049682701469734284401688778006250000) := rfl
  have hInt2 : (10634049682701469734284401688778006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3967730816565526777144376341116444152809 : Int) * 24118907122921316968310955500340859350089 + (-8999142745135810323903985153947845245111 : Int) * 10634049682701469734284401688778006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P05LogArgument.num = (24118907122921316968310955500340859350089 : Int) ∧ q11EdgeS003G028082P05LogArgument.den = (10634049682701469734284401688778006250000 : Nat) := N3.canonical hInt2 (3967730816565526777144376341116444152809) (-8999142745135810323903985153947845245111) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 24118907122921316968310955500340859350089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24118907122921316968310955500340859350089 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24118907122921316968310955500340859350089 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10634049682701469734284401688778006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10634049682701469734284401688778006250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10634049682701469734284401688778006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24118907122921316968310955500340859350089 : Int) * 1 * (42536198730805878937137606755112025000000 : Int) = (24118907122921316968310955500340859350089 : Int) * 10634049682701469734284401688778006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P05LogArgument / pow2z (2 : Int)) = N3.frac (24118907122921316968310955500340859350089) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24118907122921316968310955500340859350089 : Int) * 3 ≤ (4 : Int) * 42536198730805878937137606755112025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97788073554459564843617560519425521949733 rfl
  have hBridge42 : (q11EdgeS003G028082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (24118907122921316968310955500340859350089 : Int) * 3 < (2 : Int) * 42536198730805878937137606755112025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12715676092847806969342347009201471949732 rfl
  have hBridge46 : (q11EdgeS003G028082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24118907122921316968310955500340859350089 : Int) - (Nat.log2 10634049682701469734284401688778006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G028082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS003G028082P05LogDown_exact : rdn (q11EdgeS003G028082P05LogArgument / pow2z q11EdgeS003G028082P05LogK) = q11EdgeS003G028082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogArgument = N3.frac (24118907122921316968310955500340859350089) (10634049682701469734284401688778006250000) := rfl
  have hInt10 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21268099365402939468568803377556012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24118907122921316968310955500340859350089 : Int) * 1 * (21268099365402939468568803377556012500000 : Int) = (24118907122921316968310955500340859350089 : Int) * 10634049682701469734284401688778006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P05LogArgument / pow2z q11EdgeS003G028082P05LogK) = N3.frac (24118907122921316968310955500340859350089) (21268099365402939468568803377556012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21268099365402939468568803377556012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1246891806140 : Int) * 21268099365402939468568803377556012500000 ≤ (24118907122921316968310955500340859350089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9119117368381087214330021717609090472064 rfl
  have hInt18 : (24118907122921316968310955500340859350089 : Int) * 1099511627776 < ((1246891806140 : Int)+1) * 21268099365402939468568803377556012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12148981997021852254238781659946922027935 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P05LogArgument / pow2z q11EdgeS003G028082P05LogK)) = N3.frac (1246891806140) 1099511627776 := root129_rdn_cert (1246891806140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P05LogDown = N3.frac (311722951535) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1246891806140 : Int) * 274877906944 = (311722951535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P05LogArgument / pow2z q11EdgeS003G028082P05LogK)) = q11EdgeS003G028082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P05LogUp_exact : rup (q11EdgeS003G028082P05LogArgument / pow2z q11EdgeS003G028082P05LogK) = q11EdgeS003G028082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogArgument = N3.frac (24118907122921316968310955500340859350089) (10634049682701469734284401688778006250000) := rfl
  have hInt10 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21268099365402939468568803377556012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24118907122921316968310955500340859350089 : Int) * 1 * (21268099365402939468568803377556012500000 : Int) = (24118907122921316968310955500340859350089 : Int) * 10634049682701469734284401688778006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P05LogArgument / pow2z q11EdgeS003G028082P05LogK) = N3.frac (24118907122921316968310955500340859350089) (21268099365402939468568803377556012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21268099365402939468568803377556012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1246891806141 : Int)-1) * 21268099365402939468568803377556012500000 < (24118907122921316968310955500340859350089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9119117368381087214330021717609090472063 rfl
  have hInt18 : (24118907122921316968310955500340859350089 : Int) * 1099511627776 ≤ (1246891806141 : Int) * 21268099365402939468568803377556012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12148981997021852254238781659946922027936 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P05LogArgument / pow2z q11EdgeS003G028082P05LogK)) = N3.frac (1246891806141) 1099511627776 := root129_rup_cert (1246891806141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P05LogUp = N3.frac (1246891806141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1246891806141 : Int) * 1099511627776 = (1246891806141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P05LogArgument / pow2z q11EdgeS003G028082P05LogK)) = q11EdgeS003G028082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P05LogY_exact : logCoordinate q11EdgeS003G028082P05LogDown = q11EdgeS003G028082P05LogY := by
  have hBridge1 : q11EdgeS003G028082P05LogDown = N3.frac (311722951535) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((311722951535 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (36845044591 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P05LogDown - (1 : Rat)) = N3.frac (36845044591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((311722951535 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (586600858479 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P05LogDown + (1 : Rat)) = N3.frac (586600858479) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36845044591 : Int) * 274877906944 * (586600858479 : Int) = (36845044591 : Int) * 274877906944 * (586600858479 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P05LogDown - (1 : Rat)) / (q11EdgeS003G028082P05LogDown + (1 : Rat))) = N3.frac (36845044591) (586600858479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P05LogDown = ((q11EdgeS003G028082P05LogDown - (1 : Rat)) / (q11EdgeS003G028082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P05LogDown = N3.frac (36845044591) (586600858479) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt23 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36845044591 : Int) * 586600858479 = (36845044591 : Int) * 586600858479 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P05LogDown = q11EdgeS003G028082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P05LogH0 : Rat := ((619924109673400606100944158238648726275707867533069215019665120128922025873949397596482345137669545327796319525217576324 : Rat) / 619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795)
def q11EdgeS003G028082P05LogH1 : Rat := ((601159194934577823008910519316714273853021021077895237685683337299862035828119381712520669650009 : Rat) / 1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995)
def q11EdgeS003G028082P05LogH2 : Rat := ((1048700618150142518641100083922494455487516946173162570272202682913134624 : Rat) / 5228723062087703761234847964577633947553467304929346177535043168792357195)
def q11EdgeS003G028082P05LogH3 : Rat := ((435488904790950174837858513752110369951266062077 : Rat) / 3039066808355670213624283744934533482013233125679)
def q11EdgeS003G028082P05LogH4 : Rat := ((140641639061093061234940 : Rat) / 1261702079617099216042617)
def q11EdgeS003G028082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P05LogP1 : Rat := ((1357557310912778357281 : Rat) / 344100567168299786193441)
def q11EdgeS003G028082P05LogP2 : Rat := ((1842961852412733963506390877740600885712961 : Rat) / 118405200325545592738608457594851953844671420481)
def q11EdgeS003G028082P05LogP3 : Rat := ((2501926336476263821420218241409508684321254152593840164070419041 : Rat) / 40743296587696392944687126996708835954962082895553346837935401315265121)
def q11EdgeS003G028082P05LogP4 : Rat := ((3396508389448575803704426416385141564703082990109681141583701854032416320649283387521 : Rat) / 14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361)
def q11EdgeS003G028082P05LogP5 : Rat := ((4610954795672500299620075176451083365363879512406369399754627751231735910147321623876043378301261314890401 : Rat) / 4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201)
def q11EdgeS003G028082P05LogP6 : Rat := ((6259635393153538891617317109693900608039881531716129543344704230042799712056958675832282872633516903065398669717284289335359681 : Rat) / 1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641)
theorem q11EdgeS003G028082P05LogH6_exact : hsum (q11EdgeS003G028082P05LogY ^ 2) 6 0 = q11EdgeS003G028082P05LogH6 := by
  have hBridge1 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt2 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge6 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge8 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P05LogH5_exact : hsum (q11EdgeS003G028082P05LogY ^ 2) 5 1 = q11EdgeS003G028082P05LogH5 := by
  have hBridge1 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt2 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge6 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge8 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1357557310912778357281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 344100567168299786193441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH6)) = q11EdgeS003G028082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 5 0 q11EdgeS003G028082P05LogH6 q11EdgeS003G028082P05LogH5 q11EdgeS003G028082P05LogH6_exact hBridge32
theorem q11EdgeS003G028082P05LogH4_exact : hsum (q11EdgeS003G028082P05LogY ^ 2) 4 2 = q11EdgeS003G028082P05LogH4 := by
  have hBridge1 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt2 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge6 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge8 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogH4 = N3.frac (140641639061093061234940) (1261702079617099216042617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3785106238851297648127851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1357557310912778357281 : Int) * (1 : Int) * (3785106238851297648127851 : Int) = (1357557310912778357281 : Int) * 344100567168299786193441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH5) = N3.frac (1357557310912778357281) (3785106238851297648127851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3785106238851297648127851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1261702079617099216042617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3785106238851297648127851 + (1357557310912778357281 : Int) * 9) * (1261702079617099216042617 : Int) = (140641639061093061234940 : Int) * 9 * 3785106238851297648127851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH5)) = N3.frac (140641639061093061234940) (1261702079617099216042617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1261702079617099216042617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1261702079617099216042617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140641639061093061234940 : Int) * 1261702079617099216042617 = (140641639061093061234940 : Int) * 1261702079617099216042617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH5)) = q11EdgeS003G028082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 4 1 q11EdgeS003G028082P05LogH5 q11EdgeS003G028082P05LogH4 q11EdgeS003G028082P05LogH5_exact hBridge32
theorem q11EdgeS003G028082P05LogH3_exact : hsum (q11EdgeS003G028082P05LogY ^ 2) 3 3 = q11EdgeS003G028082P05LogH3 := by
  have hBridge1 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt2 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge6 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge8 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogH3 = N3.frac (435488904790950174837858513752110369951266062077) (3039066808355670213624283744934533482013233125679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P05LogH4 = N3.frac (140641639061093061234940) (1261702079617099216042617) := rfl
  have hInt19 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1261702079617099216042617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434152401193667173374897677847790497430461875097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1357557310912778357281 : Int) * (140641639061093061234940 : Int) * (434152401193667173374897677847790497430461875097 : Int) = (190929085326143066137262272045696074400598140 : Int) * 344100567168299786193441 * 1261702079617099216042617 := rfl
  have hBridge23 : ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH4) = N3.frac (190929085326143066137262272045696074400598140) (434152401193667173374897677847790497430461875097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (434152401193667173374897677847790497430461875097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3039066808355670213624283744934533482013233125679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 434152401193667173374897677847790497430461875097 + (190929085326143066137262272045696074400598140 : Int) * 7) * (3039066808355670213624283744934533482013233125679 : Int) = (435488904790950174837858513752110369951266062077 : Int) * 7 * 434152401193667173374897677847790497430461875097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH4)) = N3.frac (435488904790950174837858513752110369951266062077) (3039066808355670213624283744934533482013233125679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3039066808355670213624283744934533482013233125679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3039066808355670213624283744934533482013233125679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (435488904790950174837858513752110369951266062077 : Int) * 3039066808355670213624283744934533482013233125679 = (435488904790950174837858513752110369951266062077 : Int) * 3039066808355670213624283744934533482013233125679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH4)) = q11EdgeS003G028082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 3 2 q11EdgeS003G028082P05LogH4 q11EdgeS003G028082P05LogH3 q11EdgeS003G028082P05LogH4_exact hBridge32
theorem q11EdgeS003G028082P05LogH2_exact : hsum (q11EdgeS003G028082P05LogY ^ 2) 2 4 = q11EdgeS003G028082P05LogH2 := by
  have hBridge1 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt2 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge6 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge8 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogH2 = N3.frac (1048700618150142518641100083922494455487516946173162570272202682913134624) (5228723062087703761234847964577633947553467304929346177535043168792357195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P05LogH3 = N3.frac (435488904790950174837858513752110369951266062077) (3039066808355670213624283744934533482013233125679) := rfl
  have hInt19 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3039066808355670213624283744934533482013233125679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1045744612417540752246969592915526789510693460985869235507008633758471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1357557310912778357281 : Int) * (435488904790950174837858513752110369951266062077 : Int) * (1045744612417540752246969592915526789510693460985869235507008633758471439 : Int) = (591201146520353278826098201393533195364697037458666953038809830932637 : Int) * 344100567168299786193441 * 3039066808355670213624283744934533482013233125679 := rfl
  have hBridge23 : ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH3) = N3.frac (591201146520353278826098201393533195364697037458666953038809830932637) (1045744612417540752246969592915526789510693460985869235507008633758471439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1045744612417540752246969592915526789510693460985869235507008633758471439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5228723062087703761234847964577633947553467304929346177535043168792357195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1045744612417540752246969592915526789510693460985869235507008633758471439 + (591201146520353278826098201393533195364697037458666953038809830932637 : Int) * 5) * (5228723062087703761234847964577633947553467304929346177535043168792357195 : Int) = (1048700618150142518641100083922494455487516946173162570272202682913134624 : Int) * 5 * 1045744612417540752246969592915526789510693460985869235507008633758471439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH3)) = N3.frac (1048700618150142518641100083922494455487516946173162570272202682913134624) (5228723062087703761234847964577633947553467304929346177535043168792357195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5228723062087703761234847964577633947553467304929346177535043168792357195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5228723062087703761234847964577633947553467304929346177535043168792357195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1048700618150142518641100083922494455487516946173162570272202682913134624 : Int) * 5228723062087703761234847964577633947553467304929346177535043168792357195 = (1048700618150142518641100083922494455487516946173162570272202682913134624 : Int) * 5228723062087703761234847964577633947553467304929346177535043168792357195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH3)) = q11EdgeS003G028082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 2 3 q11EdgeS003G028082P05LogH3 q11EdgeS003G028082P05LogH2 q11EdgeS003G028082P05LogH3_exact hBridge32
theorem q11EdgeS003G028082P05LogH1_exact : hsum (q11EdgeS003G028082P05LogY ^ 2) 1 5 = q11EdgeS003G028082P05LogH1 := by
  have hBridge1 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt2 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge6 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge8 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogH1 = N3.frac (601159194934577823008910519316714273853021021077895237685683337299862035828119381712520669650009) (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P05LogH2 = N3.frac (1048700618150142518641100083922494455487516946173162570272202682913134624) (5228723062087703761234847964577633947553467304929346177535043168792357195) := rfl
  have hInt19 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5228723062087703761234847964577633947553467304929346177535043168792357195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1357557310912778357281 : Int) * (1048700618150142518641100083922494455487516946173162570272202682913134624 : Int) * (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 : Int) = (1423671191128475881237693026551851076495033972029979667221006472251954893752233389713123597344 : Int) * 344100567168299786193441 * 5228723062087703761234847964577633947553467304929346177535043168792357195 := rfl
  have hBridge23 : ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH2) = N3.frac (1423671191128475881237693026551851076495033972029979667221006472251954893752233389713123597344) (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 + (1423671191128475881237693026551851076495033972029979667221006472251954893752233389713123597344 : Int) * 3) * (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 : Int) = (601159194934577823008910519316714273853021021077895237685683337299862035828119381712520669650009 : Int) * 3 * 1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH2)) = N3.frac (601159194934577823008910519316714273853021021077895237685683337299862035828119381712520669650009) (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601159194934577823008910519316714273853021021077895237685683337299862035828119381712520669650009 : Int) * 1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 = (601159194934577823008910519316714273853021021077895237685683337299862035828119381712520669650009 : Int) * 1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH2)) = q11EdgeS003G028082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 1 4 q11EdgeS003G028082P05LogH2 q11EdgeS003G028082P05LogH1 q11EdgeS003G028082P05LogH2_exact hBridge32
theorem q11EdgeS003G028082P05LogH0_exact : hsum (q11EdgeS003G028082P05LogY ^ 2) 0 6 = q11EdgeS003G028082P05LogH0 := by
  have hBridge1 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt2 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge6 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge8 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P05LogH0 = N3.frac (619924109673400606100944158238648726275707867533069215019665120128922025873949397596482345137669545327796319525217576324) (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P05LogH1 = N3.frac (601159194934577823008910519316714273853021021077895237685683337299862035828119381712520669650009) (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995) := rfl
  have hInt19 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1357557310912778357281 : Int) * (601159194934577823008910519316714273853021021077895237685683337299862035828119381712520669650009 : Int) * (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 : Int) = (816108060105876197806385072185628176097941626201966057393029387892374449562467273367639929316576868948683288226865529 : Int) * 344100567168299786193441 * 1799206571230348041383018478870487268329577961317595774055386992482830242803101444968422638157995 := rfl
  have hBridge23 : ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH1) = N3.frac (816108060105876197806385072185628176097941626201966057393029387892374449562467273367639929316576868948683288226865529) (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 + (816108060105876197806385072185628176097941626201966057393029387892374449562467273367639929316576868948683288226865529 : Int) * 1) * (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 : Int) = (619924109673400606100944158238648726275707867533069215019665120128922025873949397596482345137669545327796319525217576324 : Int) * 1 * 619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH1)) = N3.frac (619924109673400606100944158238648726275707867533069215019665120128922025873949397596482345137669545327796319525217576324) (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619924109673400606100944158238648726275707867533069215019665120128922025873949397596482345137669545327796319525217576324 : Int) * 619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 = (619924109673400606100944158238648726275707867533069215019665120128922025873949397596482345137669545327796319525217576324 : Int) * 619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P05LogY ^ 2) * q11EdgeS003G028082P05LogH1)) = q11EdgeS003G028082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 0 5 q11EdgeS003G028082P05LogH1 q11EdgeS003G028082P05LogH0 q11EdgeS003G028082P05LogH1_exact hBridge32
theorem q11EdgeS003G028082P05LogP0_exact : (q11EdgeS003G028082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P05LogP0 := by
  have hBridge1 : q11EdgeS003G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P05LogP1_exact : (q11EdgeS003G028082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P05LogP1 := by
  have hBridge1 : q11EdgeS003G028082P05LogP1 = N3.frac (1357557310912778357281) (344100567168299786193441) := rfl
  have hBridge2 : q11EdgeS003G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt4 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge8 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge10 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1357557310912778357281 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 1 * 344100567168299786193441 := rfl
  have hBridge15 : (q11EdgeS003G028082P05LogP0 * (q11EdgeS003G028082P05LogY ^ 2)) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1357557310912778357281 : Int) * 344100567168299786193441 = (1357557310912778357281 : Int) * 344100567168299786193441 := rfl
  have hBridge19 : (q11EdgeS003G028082P05LogP0 * (q11EdgeS003G028082P05LogY ^ 2)) = q11EdgeS003G028082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 0 q11EdgeS003G028082P05LogP0 q11EdgeS003G028082P05LogP1 q11EdgeS003G028082P05LogP0_exact hBridge19
theorem q11EdgeS003G028082P05LogP2_exact : (q11EdgeS003G028082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P05LogP2 := by
  have hBridge1 : q11EdgeS003G028082P05LogP2 = N3.frac (1842961852412733963506390877740600885712961) (118405200325545592738608457594851953844671420481) := rfl
  have hBridge2 : q11EdgeS003G028082P05LogP1 = N3.frac (1357557310912778357281) (344100567168299786193441) := rfl
  have hBridge3 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt4 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge8 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge10 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge9.trans hBridge8
  have hInt11 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118405200325545592738608457594851953844671420481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1357557310912778357281 : Int) * (1357557310912778357281 : Int) * (118405200325545592738608457594851953844671420481 : Int) = (1842961852412733963506390877740600885712961 : Int) * 344100567168299786193441 * 344100567168299786193441 := rfl
  have hBridge15 : (q11EdgeS003G028082P05LogP1 * (q11EdgeS003G028082P05LogY ^ 2)) = N3.frac (1842961852412733963506390877740600885712961) (118405200325545592738608457594851953844671420481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118405200325545592738608457594851953844671420481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118405200325545592738608457594851953844671420481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1842961852412733963506390877740600885712961 : Int) * 118405200325545592738608457594851953844671420481 = (1842961852412733963506390877740600885712961 : Int) * 118405200325545592738608457594851953844671420481 := rfl
  have hBridge19 : (q11EdgeS003G028082P05LogP1 * (q11EdgeS003G028082P05LogY ^ 2)) = q11EdgeS003G028082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 1 q11EdgeS003G028082P05LogP1 q11EdgeS003G028082P05LogP2 q11EdgeS003G028082P05LogP1_exact hBridge19
theorem q11EdgeS003G028082P05LogP3_exact : (q11EdgeS003G028082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P05LogP3 := by
  have hBridge1 : q11EdgeS003G028082P05LogP3 = N3.frac (2501926336476263821420218241409508684321254152593840164070419041) (40743296587696392944687126996708835954962082895553346837935401315265121) := rfl
  have hBridge2 : q11EdgeS003G028082P05LogP2 = N3.frac (1842961852412733963506390877740600885712961) (118405200325545592738608457594851953844671420481) := rfl
  have hBridge3 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt4 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge8 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge10 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge9.trans hBridge8
  have hInt11 : (118405200325545592738608457594851953844671420481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40743296587696392944687126996708835954962082895553346837935401315265121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1842961852412733963506390877740600885712961 : Int) * (1357557310912778357281 : Int) * (40743296587696392944687126996708835954962082895553346837935401315265121 : Int) = (2501926336476263821420218241409508684321254152593840164070419041 : Int) * 118405200325545592738608457594851953844671420481 * 344100567168299786193441 := rfl
  have hBridge15 : (q11EdgeS003G028082P05LogP2 * (q11EdgeS003G028082P05LogY ^ 2)) = N3.frac (2501926336476263821420218241409508684321254152593840164070419041) (40743296587696392944687126996708835954962082895553346837935401315265121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40743296587696392944687126996708835954962082895553346837935401315265121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40743296587696392944687126996708835954962082895553346837935401315265121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2501926336476263821420218241409508684321254152593840164070419041 : Int) * 40743296587696392944687126996708835954962082895553346837935401315265121 = (2501926336476263821420218241409508684321254152593840164070419041 : Int) * 40743296587696392944687126996708835954962082895553346837935401315265121 := rfl
  have hBridge19 : (q11EdgeS003G028082P05LogP2 * (q11EdgeS003G028082P05LogY ^ 2)) = q11EdgeS003G028082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 2 q11EdgeS003G028082P05LogP2 q11EdgeS003G028082P05LogP3 q11EdgeS003G028082P05LogP2_exact hBridge19
theorem q11EdgeS003G028082P05LogP4_exact : (q11EdgeS003G028082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P05LogP4 := by
  have hBridge1 : q11EdgeS003G028082P05LogP4 = N3.frac (3396508389448575803704426416385141564703082990109681141583701854032416320649283387521) (14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361) := rfl
  have hBridge2 : q11EdgeS003G028082P05LogP3 = N3.frac (2501926336476263821420218241409508684321254152593840164070419041) (40743296587696392944687126996708835954962082895553346837935401315265121) := rfl
  have hBridge3 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt4 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge8 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge10 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge9.trans hBridge8
  have hInt11 : (40743296587696392944687126996708835954962082895553346837935401315265121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2501926336476263821420218241409508684321254152593840164070419041 : Int) * (1357557310912778357281 : Int) * (14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361 : Int) = (3396508389448575803704426416385141564703082990109681141583701854032416320649283387521 : Int) * 40743296587696392944687126996708835954962082895553346837935401315265121 * 344100567168299786193441 := rfl
  have hBridge15 : (q11EdgeS003G028082P05LogP3 * (q11EdgeS003G028082P05LogY ^ 2)) = N3.frac (3396508389448575803704426416385141564703082990109681141583701854032416320649283387521) (14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3396508389448575803704426416385141564703082990109681141583701854032416320649283387521 : Int) * 14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361 = (3396508389448575803704426416385141564703082990109681141583701854032416320649283387521 : Int) * 14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361 := rfl
  have hBridge19 : (q11EdgeS003G028082P05LogP3 * (q11EdgeS003G028082P05LogY ^ 2)) = q11EdgeS003G028082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 3 q11EdgeS003G028082P05LogP3 q11EdgeS003G028082P05LogP4 q11EdgeS003G028082P05LogP3_exact hBridge19
theorem q11EdgeS003G028082P05LogP5_exact : (q11EdgeS003G028082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P05LogP5 := by
  have hBridge1 : q11EdgeS003G028082P05LogP5 = N3.frac (4610954795672500299620075176451083365363879512406369399754627751231735910147321623876043378301261314890401) (4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201) := rfl
  have hBridge2 : q11EdgeS003G028082P05LogP4 = N3.frac (3396508389448575803704426416385141564703082990109681141583701854032416320649283387521) (14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361) := rfl
  have hBridge3 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt4 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge8 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge10 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge9.trans hBridge8
  have hInt11 : (14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3396508389448575803704426416385141564703082990109681141583701854032416320649283387521 : Int) * (1357557310912778357281 : Int) * (4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201 : Int) = (4610954795672500299620075176451083365363879512406369399754627751231735910147321623876043378301261314890401 : Int) * 14019791464132582140646897237951848844126581516760486551080937603762313580283907363390306271361 * 344100567168299786193441 := rfl
  have hBridge15 : (q11EdgeS003G028082P05LogP4 * (q11EdgeS003G028082P05LogY ^ 2)) = N3.frac (4610954795672500299620075176451083365363879512406369399754627751231735910147321623876043378301261314890401) (4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4610954795672500299620075176451083365363879512406369399754627751231735910147321623876043378301261314890401 : Int) * 4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201 = (4610954795672500299620075176451083365363879512406369399754627751231735910147321623876043378301261314890401 : Int) * 4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201 := rfl
  have hBridge19 : (q11EdgeS003G028082P05LogP4 * (q11EdgeS003G028082P05LogY ^ 2)) = q11EdgeS003G028082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 4 q11EdgeS003G028082P05LogP4 q11EdgeS003G028082P05LogP5 q11EdgeS003G028082P05LogP4_exact hBridge19
theorem q11EdgeS003G028082P05LogP6_exact : (q11EdgeS003G028082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P05LogP6 := by
  have hBridge1 : q11EdgeS003G028082P05LogP6 = N3.frac (6259635393153538891617317109693900608039881531716129543344704230042799712056958675832282872633516903065398669717284289335359681) (1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641) := rfl
  have hBridge2 : q11EdgeS003G028082P05LogP5 = N3.frac (4610954795672500299620075176451083365363879512406369399754627751231735910147321623876043378301261314890401) (4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201) := rfl
  have hBridge3 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hInt4 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge8 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge10 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge9.trans hBridge8
  have hInt11 : (4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4610954795672500299620075176451083365363879512406369399754627751231735910147321623876043378301261314890401 : Int) * (1357557310912778357281 : Int) * (1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641 : Int) = (6259635393153538891617317109693900608039881531716129543344704230042799712056958675832282872633516903065398669717284289335359681 : Int) * 4824218194389309583660813816881530634542415007066498043861860447332698582527690366154140560065088065913098464184343201 * 344100567168299786193441 := rfl
  have hBridge15 : (q11EdgeS003G028082P05LogP5 * (q11EdgeS003G028082P05LogY ^ 2)) = N3.frac (6259635393153538891617317109693900608039881531716129543344704230042799712056958675832282872633516903065398669717284289335359681) (1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6259635393153538891617317109693900608039881531716129543344704230042799712056958675832282872633516903065398669717284289335359681 : Int) * 1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641 = (6259635393153538891617317109693900608039881531716129543344704230042799712056958675832282872633516903065398669717284289335359681 : Int) * 1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641 := rfl
  have hBridge19 : (q11EdgeS003G028082P05LogP5 * (q11EdgeS003G028082P05LogY ^ 2)) = q11EdgeS003G028082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05LogY ^ 2) 5 q11EdgeS003G028082P05LogP5 q11EdgeS003G028082P05LogP6 q11EdgeS003G028082P05LogP5_exact hBridge19
def q11EdgeS003G028082P05LogPositive : QI := ⟨((225107131495 : Rat) / 274877906944), ((450214262991 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082P05LogPositive_exact : logPos q11EdgeS003G028082P05LogArgument q11EdgeS003G028082P05LogK = q11EdgeS003G028082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P05LogArgument q11EdgeS003G028082P05LogK q11EdgeS003G028082P05LogDown q11EdgeS003G028082P05LogUp q11EdgeS003G028082P05LogY q11EdgeS003G028082P05LogH0 q11EdgeS003G028082P05LogP6 q11EdgeS003G028082P05LogPositive
    q11EdgeS003G028082P05LogDown_exact q11EdgeS003G028082P05LogUp_exact q11EdgeS003G028082P05LogY_exact q11EdgeS003G028082P05LogH0_exact q11EdgeS003G028082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P05LogDown = N3.frac (311722951535) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G028082P05LogUp = N3.frac (1246891806141) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P05LogY = N3.frac (36845044591) (586600858479) := rfl
  have hBridge7 : q11EdgeS003G028082P05LogH0 = N3.frac (619924109673400606100944158238648726275707867533069215019665120128922025873949397596482345137669545327796319525217576324) (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795) := rfl
  have hBridge8 : q11EdgeS003G028082P05LogP6 = N3.frac (6259635393153538891617317109693900608039881531716129543344704230042799712056958675832282872633516903065398669717284289335359681) (1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (311722951535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311722951534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (586600858479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586600858478 rfl
  have hInt15 : (0 : Int) * 586600858479 ≤ (36845044591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36845044591 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G028082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36845044591 : Int) * (619924109673400606100944158238648726275707867533069215019665120128922025873949397596482345137669545327796319525217576324 : Int) * (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 : Int) = (22841131463952419778395714157503972339213809739345456394488928293037503712087721299719980231341686431425351104672325548634725863484 : Int) * 586600858479 * 619108001613294729903137773166463098099609925906867248962272090741029651424386930323114705208352968458847636236990710795 := rfl
  have hBridge21 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0) = N3.frac (22841131463952419778395714157503972339213809739345456394488928293037503712087721299719980231341686431425351104672325548634725863484) (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (22841131463952419778395714157503972339213809739345456394488928293037503712087721299719980231341686431425351104672325548634725863484 : Int) * (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 : Int) = (45682262927904839556791428315007944678427619478690912788977856586075007424175442599439960462683372862850702209344651097269451726968 : Int) * 1 * 363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) = N3.frac (45682262927904839556791428315007944678427619478690912788977856586075007424175442599439960462683372862850702209344651097269451726968) (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (973766937883295232858360739312981035164460863467885510385182082416210332081805978471001771580318434236564656783174598222397553444719385837593187372261039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36845044591 : Int) * (6259635393153538891617317109693900608039881531716129543344704230042799712056958675832282872633516903065398669717284289335359681 : Int) * (973766937883295232858360739312981035164460863467885510385182082416210332081805978471001771580318434236564656783174598222397553444719385837593187372261039 : Int) = (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471 : Int) * 586600858479 * 1660016216832992537142448765429095360313851068178203804686256459535375394838514137228475550316836811777728125896540754664144272289138519144641 := rfl
  have hBridge31 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) = N3.frac (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471) (973766937883295232858360739312981035164460863467885510385182082416210332081805978471001771580318434236564656783174598222397553444719385837593187372261039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (586600858479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (36845044591 : Int) * (36845044591 : Int) * (344100567168299786193441 : Int) = (1357557310912778357281 : Int) * 586600858479 * 586600858479 := rfl
  have hBridge36 : (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) = N3.frac (1357557310912778357281) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G028082P05LogY ^ 2) = (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogY) := pow_two q11EdgeS003G028082P05LogY
  have hBridge38 : (q11EdgeS003G028082P05LogY ^ 2) = N3.frac (1357557310912778357281) (344100567168299786193441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 344100567168299786193441 - (1357557310912778357281 : Int) * 1) * (344100567168299786193441 : Int) = (342743009857387007836160 : Int) * 1 * 344100567168299786193441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2)) = N3.frac (342743009857387007836160) (344100567168299786193441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (973766937883295232858360739312981035164460863467885510385182082416210332081805978471001771580318434236564656783174598222397553444719385837593187372261039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344100567168299786193441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (969925199299347903954653192202115668191235744527212271949956768605103038924609568922544981477518422495601915039771079398742823364844629892829398318448640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (342743009857387007836160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471 : Int) * 344100567168299786193441 * (969925199299347903954653192202115668191235744527212271949956768605103038924609568922544981477518422495601915039771079398742823364844629892829398318448640 : Int) = (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471 : Int) * 973766937883295232858360739312981035164460863467885510385182082416210332081805978471001771580318434236564656783174598222397553444719385837593187372261039 * (342743009857387007836160 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))) = N3.frac (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471) (969925199299347903954653192202115668191235744527212271949956768605103038924609568922544981477518422495601915039771079398742823364844629892829398318448640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (969925199299347903954653192202115668191235744527212271949956768605103038924609568922544981477518422495601915039771079398742823364844629892829398318448640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471 : Int) * (484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320 : Int) = (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471 : Int) * 1 * 969925199299347903954653192202115668191235744527212271949956768605103038924609568922544981477518422495601915039771079398742823364844629892829398318448640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2)))) = N3.frac (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471) (484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G028082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G028082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G028082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1246891806141 : Int) * 274877906944 - (311722951535 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G028082P05LogUp - q11EdgeS003G028082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1246891806140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (311722951535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1246891806140 : Int) = (1 : Int) * 1099511627776 * (311722951535 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G028082P05LogUp - q11EdgeS003G028082P05LogDown) / q11EdgeS003G028082P05LogDown) = N3.frac (1) (1246891806140) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((45682262927904839556791428315007944678427619478690912788977856586075007424175442599439960462683372862850702209344651097269451726968 : Int) * 484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320 - (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471 : Int) * 363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805) * (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) = (4697182887901972290475417420206286838273970463987281270798870901727745926807025827148015593469727925030774152226894439019277099880783688225633479162037597 : Int) * 363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 * 484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) = N3.frac (4697182887901972290475417420206286838273970463987281270798870901727745926807025827148015593469727925030774152226894439019277099880783688225633479162037597) (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G028082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4697182887901972290475417420206286838273970463987281270798870901727745926807025827148015593469727925030774152226894439019277099880783688225633479162037597 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640) * (3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 : Int) = (2916409321018680084271637887684072773366046060825251576073048315026918520087976824941081571443634908115372838609621154502970065038875521450626549325519708213933490193613 : Int) * 37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) + ((q11EdgeS003G028082P05LogK : Rat) * L2.lo)) = N3.frac (2916409321018680084271637887684072773366046060825251576073048315026918520087976824941081571443634908115372838609621154502970065038875521450626549325519708213933490193613) (3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((45682262927904839556791428315007944678427619478690912788977856586075007424175442599439960462683372862850702209344651097269451726968 : Int) * 484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320 + (230636545184143956571092765014459006263951448142438173778468094639633277229220602742884776479507503894596838574925421003985073199468535471 : Int) * 363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805) * (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) = (4697182887902007808503375778375598786559782690674245919321884837206507810893600330672708893442550329286351996382494206932417638395618301926906197316500131 : Int) * 363169285237576805540827050255259623517305175991997910842757830311070180793939498483806642932408863859608032999678660047895412580805 * 484962599649673951977326596101057834095617872263606135974978384302551519462304784461272490738759211247800957519885539699371411682422314946414699159224320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) = N3.frac (4697182887902007808503375778375598786559782690674245919321884837206507810893600330672708893442550329286351996382494206932417638395618301926906197316500131) (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1246891806140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4697182887902007808503375778375598786559782690674245919321884837206507810893600330672708893442550329286351996382494206932417638395618301926906197316500131 : Int) * 1246891806140 + (1 : Int) * 37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640) * (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) = (4697182887931955972401111867401250059013641670546171005163878220594091209542572438191507820693569678732411112071022837404977803965182703667635498417683107 : Int) * 37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 * 1246891806140 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) + ((q11EdgeS003G028082P05LogUp - q11EdgeS003G028082P05LogDown) / q11EdgeS003G028082P05LogDown)) = N3.frac (4697182887931955972401111867401250059013641670546171005163878220594091209542572438191507820693569678732411112071022837404977803965182703667635498417683107) (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G028082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4697182887931955972401111867401250059013641670546171005163878220594091209542572438191507820693569678732411112071022837404977803965182703667635498417683107 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640) * (3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 : Int) = (2916409321021539551011582018330586532506244325372472873107347201805811319008190519192598742752384986517430003911040685147556759547755202274797006970477444062443653675827 : Int) * 37342120173024894302254147899781453225362576164297672470073335591296466998597468403517981786884459266080673729031186556851598699546518250873931835260272640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) + ((q11EdgeS003G028082P05LogUp - q11EdgeS003G028082P05LogDown) / q11EdgeS003G028082P05LogDown)) + ((q11EdgeS003G028082P05LogK : Rat) * L2.hi)) = N3.frac (2916409321021539551011582018330586532506244325372472873107347201805811319008190519192598742752384986517430003911040685147556759547755202274797006970477444062443653675827) (3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (900428525980 : Int) * 3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 ≤ (2916409321018680084271637887684072773366046060825251576073048315026918520087976824941081571443634908115372838609621154502970065038875521450626549325519708213933490193613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1723116540243576230678753125368168061866158424119317729348255222684856079166839819116329134500399864882881220758069327772826518485380840686677980750569446580363028594688 rfl
  have hInt114 : (2916409321018680084271637887684072773366046060825251576073048315026918520087976824941081571443634908115372838609621154502970065038875521450626549325519708213933490193613 : Int) * 1099511627776 < ((900428525980 : Int)+1) * 3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1838105552673379173817835381309598091980827980709485568655259600398684551039980516607355346823267591370234788861756660696449785716366886790770657713430553419636971405311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) + ((q11EdgeS003G028082P05LogK : Rat) * L2.lo))) = N3.frac (900428525980) 1099511627776 := root129_rdn_cert (900428525980 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((900428525982 : Int)-1) * 3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 < (2916409321021539551011582018330586532506244325372472873107347201805811319008190519192598742752384986517430003911040685147556759547755202274797006970477444062443653675827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305911377133923992627715190510593955704731939166484736509887139370129565212038466691487628990227216197859033645674341513088963398626243307572963805407841389350592970751 rfl
  have hInt118 : (2916409321021539551011582018330586532506244325372472873107347201805811319008190519192598742752384986517430003911040685147556759547755202274797006970477444062443653675827 : Int) * 1099511627776 ≤ (900428525982 : Int) * 3561222092916955404496588506677766153846986404828803298003514823083540630206820335723684481323667456253116009619825988469276304201747727477448638464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2255310715783031411868873316167172198142254465662318561493627683713411064994781869032196852333440240055256975974151646956187340803121484169875674658592158610649407029248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) + ((q11EdgeS003G028082P05LogUp - q11EdgeS003G028082P05LogDown) / q11EdgeS003G028082P05LogDown)) + ((q11EdgeS003G028082P05LogK : Rat) * L2.hi))) = N3.frac (900428525982) 1099511627776 := root129_rup_cert (900428525982 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G028082P05LogPositive.lo = N3.frac (225107131495) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G028082P05LogPositive.hi = N3.frac (450214262991) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (900428525980 : Int) * 274877906944 = (225107131495 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) + ((q11EdgeS003G028082P05LogK : Rat) * L2.lo))) = q11EdgeS003G028082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (900428525982 : Int) * 549755813888 = (450214262991 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G028082P05LogY * q11EdgeS003G028082P05LogP6) / ((1 : Rat) - (q11EdgeS003G028082P05LogY ^ 2))))) + ((q11EdgeS003G028082P05LogUp - q11EdgeS003G028082P05LogDown) / q11EdgeS003G028082P05LogDown)) + ((q11EdgeS003G028082P05LogK : Rat) * L2.hi))) = q11EdgeS003G028082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G028082P05LogValue : QI := ⟨((225107131495 : Rat) / 274877906944), ((450214262991 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082P05LogValue_exact : logI q11EdgeS003G028082P05LogArgument = q11EdgeS003G028082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P05LogArgument q11EdgeS003G028082P05LogK q11EdgeS003G028082P05LogPositive q11EdgeS003G028082P05LogValue q11EdgeS003G028082P05LogK_exact q11EdgeS003G028082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P05LogArgument = N3.frac (24118907122921316968310955500340859350089) (10634049682701469734284401688778006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10634049682701469734284401688778006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10634049682701469734284401688778006249999 rfl
  have hInt7 : (0 : Int) * 10634049682701469734284401688778006250000 < (24118907122921316968310955500340859350089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24118907122921316968310955500340859350088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P05LogPositive.lo = N3.frac (225107131495) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G028082P05LogPositive.hi = N3.frac (450214262991) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G028082P05LogValue.lo = N3.frac (225107131495) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G028082P05LogValue.hi = N3.frac (450214262991) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (225107131495 : Int) * 274877906944 = (225107131495 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G028082P05LogPositive.lo = q11EdgeS003G028082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (450214262991 : Int) * 549755813888 = (450214262991 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G028082P05LogPositive.hi = q11EdgeS003G028082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P05AtanMagnitude : Rat := ((149939808770414501533 : Rat) / 40459373065000000000)
def q11EdgeS003G028082P05AtanReduced : Rat := ((40459373065000000000 : Rat) / 149939808770414501533)
def q11EdgeS003G028082P05AtanRatio : Rat := ((11897683489585498467 : Rat) / 640218608146658006132)
def q11EdgeS003G028082P05AtanDown : Rat := ((10216542579 : Rat) / 549755813888)
def q11EdgeS003G028082P05AtanUp : Rat := ((20433085159 : Rat) / 1099511627776)
def q11EdgeS003G028082P05AtanIndex : Nat := 1
theorem q11EdgeS003G028082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P05AtanArgument = q11EdgeS003G028082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P05AtanArgument = N3.frac (149939808770414501533) (40459373065000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40459373065000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459373064999999999 rfl
  have hInt5 : (0 : Int) * 40459373065000000000 ≤ (149939808770414501533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149939808770414501533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P05AtanMagnitude = N3.frac (149939808770414501533) (40459373065000000000) := rfl
  have hInt8 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (149939808770414501533 : Int) * 40459373065000000000 = (149939808770414501533 : Int) * 40459373065000000000 := rfl
  have hBridge11 : q11EdgeS003G028082P05AtanArgument = q11EdgeS003G028082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P05AtanMagnitude = q11EdgeS003G028082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P05AtanMagnitude = N3.frac (149939808770414501533) (40459373065000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40459373065000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459373064999999999 rfl
  have hInt5 : (1 : Int) * 40459373065000000000 < (149939808770414501533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109480435705414501532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40459373065000000000 * (149939808770414501533 : Int) = (40459373065000000000 : Int) * 1 * (149939808770414501533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P05AtanMagnitude) = N3.frac (40459373065000000000) (149939808770414501533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P05AtanReduced = N3.frac (40459373065000000000) (149939808770414501533) := rfl
  have hInt14 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40459373065000000000 : Int) * 149939808770414501533 = (40459373065000000000 : Int) * 149939808770414501533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P05AtanMagnitude) = q11EdgeS003G028082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P05AtanIndex_exact : atIdx q11EdgeS003G028082P05AtanReduced = q11EdgeS003G028082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P05AtanReduced = N3.frac (40459373065000000000) (149939808770414501533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (149939808770414501533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149939808770414501532 rfl
  have hInt12 : (1 : Int) * 149939808770414501533 ≤ (40459373065000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173735175749585498467 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (149939808770414501533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149939808770414501532 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (40459373065000000000 : Int) * 8 < (3 : Int) * 149939808770414501533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126144441791243504598 rfl
  have hBridge25 : q11EdgeS003G028082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P05AtanIndex]
theorem q11EdgeS003G028082P05AtanRatio_exact : (q11EdgeS003G028082P05AtanReduced - (q11EdgeS003G028082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P05AtanReduced * ((q11EdgeS003G028082P05AtanIndex : Rat) / 4)) = q11EdgeS003G028082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P05AtanReduced = N3.frac (40459373065000000000) (149939808770414501533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (599759235081658006132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40459373065000000000 : Int) * 4 - (1 : Int) * 149939808770414501533) * (599759235081658006132 : Int) = (11897683489585498467 : Int) * 149939808770414501533 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P05AtanReduced - ((q11EdgeS003G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (11897683489585498467) (599759235081658006132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40459373065000000000 : Int) * (1 : Int) * (149939808770414501533 : Int) = (10114843266250000000 : Int) * 149939808770414501533 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P05AtanReduced * ((q11EdgeS003G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (10114843266250000000) (149939808770414501533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 149939808770414501533 + (10114843266250000000 : Int) * 1) * (149939808770414501533 : Int) = (160054652036664501533 : Int) * 1 * 149939808770414501533 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P05AtanReduced * ((q11EdgeS003G028082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (160054652036664501533) (149939808770414501533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (599759235081658006132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (149939808770414501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (640218608146658006132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160054652036664501533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11897683489585498467 : Int) * 149939808770414501533 * (640218608146658006132 : Int) = (11897683489585498467 : Int) * 599759235081658006132 * (160054652036664501533 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P05AtanReduced - ((q11EdgeS003G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P05AtanReduced * ((q11EdgeS003G028082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11897683489585498467) (640218608146658006132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P05AtanRatio = N3.frac (11897683489585498467) (640218608146658006132) := rfl
  have hInt35 : (640218608146658006132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (640218608146658006132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11897683489585498467 : Int) * 640218608146658006132 = (11897683489585498467 : Int) * 640218608146658006132 := rfl
  have hBridge38 : ((q11EdgeS003G028082P05AtanReduced - ((q11EdgeS003G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P05AtanReduced * ((q11EdgeS003G028082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P05AtanDown_exact : rdn q11EdgeS003G028082P05AtanRatio = q11EdgeS003G028082P05AtanDown := by
  have hBridge1 : q11EdgeS003G028082P05AtanRatio = N3.frac (11897683489585498467) (640218608146658006132) := rfl
  have hInt2 : 0 < (640218608146658006132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20433085158 : Int) * 640218608146658006132 ≤ (11897683489585498467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400895770577880430536 rfl
  have hInt4 : (11897683489585498467 : Int) * 1099511627776 < ((20433085158 : Int)+1) * 640218608146658006132 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239322837568777575595 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P05AtanRatio) = N3.frac (20433085158) 1099511627776 := root129_rdn_cert (20433085158 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20433085158 : Int) * 549755813888 = (10216542579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P05AtanRatio) = q11EdgeS003G028082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P05AtanUp_exact : rup q11EdgeS003G028082P05AtanRatio = q11EdgeS003G028082P05AtanUp := by
  have hBridge1 : q11EdgeS003G028082P05AtanRatio = N3.frac (11897683489585498467) (640218608146658006132) := rfl
  have hInt2 : 0 < (640218608146658006132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20433085159 : Int)-1) * 640218608146658006132 < (11897683489585498467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400895770577880430535 rfl
  have hInt4 : (11897683489585498467 : Int) * 1099511627776 ≤ (20433085159 : Int) * 640218608146658006132 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239322837568777575596 rfl
  have hBridge5 : (rup q11EdgeS003G028082P05AtanRatio) = N3.frac (20433085159) 1099511627776 := root129_rup_cert (20433085159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P05AtanUp = N3.frac (20433085159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20433085159 : Int) * 1099511627776 = (20433085159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P05AtanRatio) = q11EdgeS003G028082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P05AtanH0 : Rat := ((970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G028082P05AtanH1 : Rat := ((3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G028082P05AtanH2 : Rat := ((2125213631047934993831392931104100096015067211477793828816926967835788213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G028082P05AtanH3 : Rat := ((1004512556345574681633156903078011071060746197751 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G028082P05AtanH4 : Rat := ((3323606604259813550700815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G028082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P05AtanP1 : Rat := ((104377742268519971241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G028082P05AtanP2 : Rat := ((10894713081073580632184010599267467080081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G028082P05AtanP3 : Rat := ((1137165554065771325451123927614550193013527393112264363950521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G028082P05AtanP4 : Rat := ((118694773118915792312932193859196443886602148309347881538692510195965056066966561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G028082P05AtanP5 : Rat := ((12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G028082P05AtanP6 : Rat := ((1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G028082P05AtanH6_exact : hsum (-q11EdgeS003G028082P05AtanDown ^ 2) 6 0 = q11EdgeS003G028082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge8 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (-104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P05AtanH5_exact : hsum (-q11EdgeS003G028082P05AtanDown ^ 2) 5 1 = q11EdgeS003G028082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge8 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (-104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-104377742268519971241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH6)) = q11EdgeS003G028082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P05AtanDown ^ 2) 5 0 q11EdgeS003G028082P05AtanH6 q11EdgeS003G028082P05AtanH5 q11EdgeS003G028082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_27d499d5066ea7f8 : q11EdgeS003G028082P05AtanH4 = N3.frac (3323606604259813550700815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanH4_exact : hsum (-q11EdgeS003G028082P05AtanDown ^ 2) 4 2 = q11EdgeS003G028082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge8 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (-104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P05AtanH4 = N3.frac (3323606604259813550700815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_27d499d5066ea7f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-104377742268519971241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-104377742268519971241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH5) = N3.frac (-104377742268519971241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-104377742268519971241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323606604259813550700815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH5)) = N3.frac (3323606604259813550700815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323606604259813550700815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323606604259813550700815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH5)) = q11EdgeS003G028082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P05AtanDown ^ 2) 4 1 q11EdgeS003G028082P05AtanH5 q11EdgeS003G028082P05AtanH4 q11EdgeS003G028082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3511ac32505e6e6b : q11EdgeS003G028082P05AtanH3 = N3.frac (1004512556345574681633156903078011071060746197751) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanH3_exact : hsum (-q11EdgeS003G028082P05AtanDown ^ 2) 3 3 = q11EdgeS003G028082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge8 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (-104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P05AtanH3 = N3.frac (1004512556345574681633156903078011071060746197751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3511ac32505e6e6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P05AtanH4 = N3.frac (3323606604259813550700815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_27d499d5066ea7f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-104377742268519971241 : Int) * (3323606604259813550700815 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-38545617060153518839488487776214993243917935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH4) = N3.frac (-38545617060153518839488487776214993243917935) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-38545617060153518839488487776214993243917935 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004512556345574681633156903078011071060746197751 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH4)) = N3.frac (1004512556345574681633156903078011071060746197751) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004512556345574681633156903078011071060746197751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004512556345574681633156903078011071060746197751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH4)) = q11EdgeS003G028082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P05AtanDown ^ 2) 3 2 q11EdgeS003G028082P05AtanH4 q11EdgeS003G028082P05AtanH3 q11EdgeS003G028082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cdb88d84ca348d60 : q11EdgeS003G028082P05AtanH2 = N3.frac (2125213631047934993831392931104100096015067211477793828816926967835788213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanH2_exact : hsum (-q11EdgeS003G028082P05AtanDown ^ 2) 2 4 = q11EdgeS003G028082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge8 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (-104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P05AtanH2 = N3.frac (2125213631047934993831392931104100096015067211477793828816926967835788213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cdb88d84ca348d60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P05AtanH3 = N3.frac (1004512556345574681633156903078011071060746197751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3511ac32505e6e6b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-104377742268519971241 : Int) * (1004512556345574681633156903078011071060746197751 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-104848752711730539702374895444748667974870390137046034626098618878991 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH3) = N3.frac (-104848752711730539702374895444748667974870390137046034626098618878991) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-104848752711730539702374895444748667974870390137046034626098618878991 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125213631047934993831392931104100096015067211477793828816926967835788213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH3)) = N3.frac (2125213631047934993831392931104100096015067211477793828816926967835788213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125213631047934993831392931104100096015067211477793828816926967835788213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125213631047934993831392931104100096015067211477793828816926967835788213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH3)) = q11EdgeS003G028082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P05AtanDown ^ 2) 2 3 q11EdgeS003G028082P05AtanH3 q11EdgeS003G028082P05AtanH2 q11EdgeS003G028082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58bee0ca6cca259c : q11EdgeS003G028082P05AtanH1 = N3.frac (3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanH1_exact : hsum (-q11EdgeS003G028082P05AtanDown ^ 2) 1 5 = q11EdgeS003G028082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge8 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (-104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P05AtanH1 = N3.frac (3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58bee0ca6cca259c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P05AtanH2 = N3.frac (2125213631047934993831392931104100096015067211477793828816926967835788213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cdb88d84ca348d60
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-104377742268519971241 : Int) * (2125213631047934993831392931104100096015067211477793828816926967835788213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-221825000647066851508877412099450677227079565671439789322144632305654706920418228965326782333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH2) = N3.frac (-221825000647066851508877412099450677227079565671439789322144632305654706920418228965326782333) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-221825000647066851508877412099450677227079565671439789322144632305654706920418228965326782333 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH2)) = N3.frac (3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH2)) = q11EdgeS003G028082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P05AtanDown ^ 2) 1 4 q11EdgeS003G028082P05AtanH2 q11EdgeS003G028082P05AtanH1 q11EdgeS003G028082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6950afc73f60b579 : q11EdgeS003G028082P05AtanH0 = N3.frac (970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanH0_exact : hsum (-q11EdgeS003G028082P05AtanDown ^ 2) 0 6 = q11EdgeS003G028082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge8 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (-104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P05AtanH0 = N3.frac (970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6950afc73f60b579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P05AtanH1 = N3.frac (3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58bee0ca6cca259c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-104377742268519971241 : Int) * (3211658778238489978047361480557754632820042359378420510435201609116968170354030197496074345709961 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-111741897403135614722239228647646518419698189486881448491469681124153542660516743041010290496474849869499539815743867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH1) = N3.frac (-111741897403135614722239228647646518419698189486881448491469681124153542660516743041010290496474849869499539815743867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-111741897403135614722239228647646518419698189486881448491469681124153542660516743041010290496474849869499539815743867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH1)) = N3.frac (970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P05AtanDown ^ 2)) * q11EdgeS003G028082P05AtanH1)) = q11EdgeS003G028082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P05AtanDown ^ 2) 0 5 q11EdgeS003G028082P05AtanH1 q11EdgeS003G028082P05AtanH0 q11EdgeS003G028082P05AtanH1_exact hBridge33
theorem q11EdgeS003G028082P05AtanP0_exact : (q11EdgeS003G028082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb2e056428d13346 : q11EdgeS003G028082P05AtanP1 = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanP1_exact : (q11EdgeS003G028082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P05AtanP1 = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fb2e056428d13346
  have hBridge2 : q11EdgeS003G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge10 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (104377742268519971241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P05AtanP0 * (q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104377742268519971241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (104377742268519971241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P05AtanP0 * (q11EdgeS003G028082P05AtanDown ^ 2)) = q11EdgeS003G028082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05AtanDown ^ 2) 0 q11EdgeS003G028082P05AtanP0 q11EdgeS003G028082P05AtanP1 q11EdgeS003G028082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd2958180a269e53 : q11EdgeS003G028082P05AtanP2 = N3.frac (10894713081073580632184010599267467080081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanP2_exact : (q11EdgeS003G028082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P05AtanP2 = N3.frac (10894713081073580632184010599267467080081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd2958180a269e53
  have hBridge2 : q11EdgeS003G028082P05AtanP1 = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fb2e056428d13346
  have hBridge3 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge10 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104377742268519971241 : Int) * (104377742268519971241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10894713081073580632184010599267467080081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P05AtanP1 * (q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (10894713081073580632184010599267467080081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10894713081073580632184010599267467080081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10894713081073580632184010599267467080081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P05AtanP1 * (q11EdgeS003G028082P05AtanDown ^ 2)) = q11EdgeS003G028082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05AtanDown ^ 2) 1 q11EdgeS003G028082P05AtanP1 q11EdgeS003G028082P05AtanP2 q11EdgeS003G028082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c101be9ff76f4540 : q11EdgeS003G028082P05AtanP3 = N3.frac (1137165554065771325451123927614550193013527393112264363950521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanP3_exact : (q11EdgeS003G028082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P05AtanP3 = N3.frac (1137165554065771325451123927614550193013527393112264363950521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c101be9ff76f4540
  have hBridge2 : q11EdgeS003G028082P05AtanP2 = N3.frac (10894713081073580632184010599267467080081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd2958180a269e53
  have hBridge3 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge10 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10894713081073580632184010599267467080081 : Int) * (104377742268519971241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1137165554065771325451123927614550193013527393112264363950521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P05AtanP2 * (q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (1137165554065771325451123927614550193013527393112264363950521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1137165554065771325451123927614550193013527393112264363950521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1137165554065771325451123927614550193013527393112264363950521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P05AtanP2 * (q11EdgeS003G028082P05AtanDown ^ 2)) = q11EdgeS003G028082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05AtanDown ^ 2) 2 q11EdgeS003G028082P05AtanP2 q11EdgeS003G028082P05AtanP3 q11EdgeS003G028082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9eb3f405a5304a92 : q11EdgeS003G028082P05AtanP4 = N3.frac (118694773118915792312932193859196443886602148309347881538692510195965056066966561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanP4_exact : (q11EdgeS003G028082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P05AtanP4 = N3.frac (118694773118915792312932193859196443886602148309347881538692510195965056066966561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9eb3f405a5304a92
  have hBridge2 : q11EdgeS003G028082P05AtanP3 = N3.frac (1137165554065771325451123927614550193013527393112264363950521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c101be9ff76f4540
  have hBridge3 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge10 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1137165554065771325451123927614550193013527393112264363950521 : Int) * (104377742268519971241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (118694773118915792312932193859196443886602148309347881538692510195965056066966561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P05AtanP3 * (q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (118694773118915792312932193859196443886602148309347881538692510195965056066966561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118694773118915792312932193859196443886602148309347881538692510195965056066966561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (118694773118915792312932193859196443886602148309347881538692510195965056066966561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P05AtanP3 * (q11EdgeS003G028082P05AtanDown ^ 2)) = q11EdgeS003G028082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05AtanDown ^ 2) 3 q11EdgeS003G028082P05AtanP3 q11EdgeS003G028082P05AtanP4 q11EdgeS003G028082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f629bc4ed40533e9 : q11EdgeS003G028082P05AtanP5 = N3.frac (12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanP5_exact : (q11EdgeS003G028082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P05AtanP5 = N3.frac (12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f629bc4ed40533e9
  have hBridge2 : q11EdgeS003G028082P05AtanP4 = N3.frac (118694773118915792312932193859196443886602148309347881538692510195965056066966561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9eb3f405a5304a92
  have hBridge3 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge10 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118694773118915792312932193859196443886602148309347881538692510195965056066966561 : Int) * (104377742268519971241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P05AtanP4 * (q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P05AtanP4 * (q11EdgeS003G028082P05AtanDown ^ 2)) = q11EdgeS003G028082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05AtanDown ^ 2) 4 q11EdgeS003G028082P05AtanP4 q11EdgeS003G028082P05AtanP5 q11EdgeS003G028082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9f15315dbeaf11c0 : q11EdgeS003G028082P05AtanP6 = N3.frac (1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanP6_exact : (q11EdgeS003G028082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P05AtanP6 = N3.frac (1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9f15315dbeaf11c0
  have hBridge2 : q11EdgeS003G028082P05AtanP5 = N3.frac (12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f629bc4ed40533e9
  have hBridge3 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10216542579 : Int) * (10216542579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (104377742268519971241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P05AtanDown ^ 2) = (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanDown) := pow_two q11EdgeS003G028082P05AtanDown
  have hBridge10 : (q11EdgeS003G028082P05AtanDown ^ 2) = N3.frac (104377742268519971241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12389092437226644954113108219098472314767702208678728496727119768800797729736006556028075529828672201 : Int) * (104377742268519971241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P05AtanP5 * (q11EdgeS003G028082P05AtanDown ^ 2)) = N3.frac (1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P05AtanP5 * (q11EdgeS003G028082P05AtanDown ^ 2)) = q11EdgeS003G028082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P05AtanDown ^ 2) 5 q11EdgeS003G028082P05AtanP5 q11EdgeS003G028082P05AtanP6 q11EdgeS003G028082P05AtanP5_exact hBridge19
def q11EdgeS003G028082P05AtanSeries : QI := ⟨((38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109 : Rat) / (5005 * 2 ^ 507)), ((38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G028082P05AtanShifted : QI := ⟨((52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533 : Rat) / (477313995361328125 * 2 ^ 507)), ((52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G028082P05AtanPositive : QI := ⟨((261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909 : Rat) / (477313995361328125 * 2 ^ 507)), ((261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G028082P05AtanValue : QI := ⟨((1437321204103 : Rat) / 1099511627776), ((1437321204105 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_89b0f783c2e14f5a : q11EdgeS003G028082P05AtanSeries.lo = N3.frac (38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63843b693065cfc0 : q11EdgeS003G028082P05AtanSeries.hi = N3.frac (38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanSeries_exact : atser q11EdgeS003G028082P05AtanRatio = q11EdgeS003G028082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P05AtanRatio q11EdgeS003G028082P05AtanDown q11EdgeS003G028082P05AtanUp q11EdgeS003G028082P05AtanH0 q11EdgeS003G028082P05AtanP6 q11EdgeS003G028082P05AtanSeries
    q11EdgeS003G028082P05AtanDown_exact q11EdgeS003G028082P05AtanUp_exact q11EdgeS003G028082P05AtanH0_exact q11EdgeS003G028082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P05AtanDown = N3.frac (10216542579) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G028082P05AtanUp = N3.frac (20433085159) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P05AtanH0 = N3.frac (970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6950afc73f60b579
  have hBridge7 : q11EdgeS003G028082P05AtanP6 = N3.frac (1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9f15315dbeaf11c0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10216542579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10216542579 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10216542579 : Int) * (970753690781756832175833308838890997638745077434781724449754479799490430907030752722206510229867846539605814141344202373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (9917746415593218472348558214558986928516027543739099583411961988967489369864737275648842970594443931714920610051003367838547339967 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanH0) = N3.frac (9917746415593218472348558214558986928516027543739099583411961988967489369864737275648842970594443931714920610051003367838547339967) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10216542579 : Int) * (1293145497353712687492209149388509399518408523978756580589495508180602677771723395861977583355816747656721039069736171441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13211476034556337495496675505501078093521542779545509097069025779456370079336228916034366387498223509756188971181082145823420286339 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanP6) = N3.frac (13211476034556337495496675505501078093521542779545509097069025779456370079336228916034366387498223509756188971181082145823420286339) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13211476034556337495496675505501078093521542779545509097069025779456370079336228916034366387498223509756188971181082145823420286339 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13211476034556337495496675505501078093521542779545509097069025779456370079336228916034366387498223509756188971181082145823420286339 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanP6) / (13 : Rat)) = N3.frac (13211476034556337495496675505501078093521542779545509097069025779456370079336228916034366387498223509756188971181082145823420286339) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((9917746415593218472348558214558986928516027543739099583411961988967489369864737275648842970594443931714920610051003367838547339967 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13211476034556337495496675505501078093521542779545509097069025779456370079336228916034366387498223509756188971181082145823420286339 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanH0) - ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanP6) / (13 : Rat))) = N3.frac (38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((9917746415593218472348558214558986928516027543739099583411961988967489369864737275648842970594443931714920610051003367838547339967 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13211476034556337495496675505501078093521542779545509097069025779456370079336228916034366387498223509756188971181082145823420286339 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (38966914071153517497401176613466284104289189798722786271866691144522803167069851237790072641838600834058796531504032982168477209008410748972739328531483139 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanH0) + ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanP6) / (13 : Rat))) = N3.frac (38966914071153517497401176613466284104289189798722786271866691144522803167069851237790072641838600834058796531504032982168477209008410748972739328531483139) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20433085159 : Int) * 549755813888 - (10216542579 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G028082P05AtanUp - q11EdgeS003G028082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((38966914071153517497401176613466284104289189798722786271866691144522803167069851237790072641838600834058796531504032982168477209008410748972739328531483139 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanH0) + ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P05AtanUp - q11EdgeS003G028082P05AtanDown)) = N3.frac (38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082P05AtanSeries.lo = N3.frac (38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89b0f783c2e14f5a
  have hBridge52 : q11EdgeS003G028082P05AtanSeries.hi = N3.frac (38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63843b693065cfc0
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanH0) - ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanP6) / (13 : Rat))) = q11EdgeS003G028082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanH0) + ((q11EdgeS003G028082P05AtanDown * q11EdgeS003G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P05AtanUp - q11EdgeS003G028082P05AtanDown)) = q11EdgeS003G028082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1d35d14cfd4b2d8 : q11EdgeS003G028082P05AtanShifted.lo = N3.frac (52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc1e3b7d5bd280a5 : q11EdgeS003G028082P05AtanShifted.hi = N3.frac (52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanShifted_exact : atanS q11EdgeS003G028082P05AtanReduced = q11EdgeS003G028082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P05AtanReduced q11EdgeS003G028082P05AtanRatio q11EdgeS003G028082P05AtanIndex q11EdgeS003G028082P05AtanSeries q11EdgeS003G028082P05AtanShifted
    q11EdgeS003G028082P05AtanIndex_exact q11EdgeS003G028082P05AtanRatio_exact q11EdgeS003G028082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P05AtanSeries.lo = N3.frac (38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89b0f783c2e14f5a
  have hBridge9 : q11EdgeS003G028082P05AtanSeries.hi = N3.frac (38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63843b693065cfc0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (38966914071153517497391003776919675724417657358583550441734679556582553125065108087939891236877511937793450069385659350065964943500601315720455294911002109 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P05AtanSeries.lo) = N3.frac (52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (38966914073060786966924069816355065126642070335865331890035414363523057144477686388277490479814935312309867981168941892112647148899977780012148247959947779 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P05AtanSeries.hi) = N3.frac (52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P05AtanShifted.lo = N3.frac (52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1d35d14cfd4b2d8
  have hBridge21 : q11EdgeS003G028082P05AtanShifted.hi = N3.frac (52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc1e3b7d5bd280a5
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P05AtanSeries.lo) = q11EdgeS003G028082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P05AtanSeries.hi) = q11EdgeS003G028082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a1cedc5187b6a0fd : q11EdgeS003G028082P05AtanPositive.lo = N3.frac (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b70cc40a1ea420d1 : q11EdgeS003G028082P05AtanPositive.hi = N3.frac (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P05AtanPositive_exact : atanP q11EdgeS003G028082P05AtanMagnitude = q11EdgeS003G028082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P05AtanMagnitude q11EdgeS003G028082P05AtanReduced q11EdgeS003G028082P05AtanShifted q11EdgeS003G028082P05AtanPositive
    q11EdgeS003G028082P05AtanReduced_exact q11EdgeS003G028082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P05AtanMagnitude = N3.frac (149939808770414501533) (40459373065000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40459373065000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459373064999999999 rfl
  have hInt7 : (1 : Int) * 40459373065000000000 < (149939808770414501533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109480435705414501532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P05AtanShifted.lo = N3.frac (52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1d35d14cfd4b2d8
  have hBridge24 : q11EdgeS003G028082P05AtanShifted.hi = N3.frac (52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc1e3b7d5bd280a5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (52709873602819941319015844609842325850165488192530645887993131383874983548737824088728491514496721877369267574327141286067841821897646579574727762530009693686448268913811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P05AtanShifted.hi) = N3.frac (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (52709873602638049927859915429933520188254962615745267652171133366783751051247729916779885638184961472000724501085085677268768574365914341561042265292226480413269331399533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P05AtanShifted.lo) = N3.frac (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P05AtanPositive.lo = N3.frac (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1cedc5187b6a0fd
  have hBridge46 : q11EdgeS003G028082P05AtanPositive.hi = N3.frac (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b70cc40a1ea420d1
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P05AtanShifted.hi) = q11EdgeS003G028082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P05AtanShifted.lo) = q11EdgeS003G028082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P05AtanValue_exact : atanI q11EdgeS003G028082P05AtanArgument = q11EdgeS003G028082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P05AtanArgument q11EdgeS003G028082P05AtanMagnitude q11EdgeS003G028082P05AtanPositive q11EdgeS003G028082P05AtanValue
    q11EdgeS003G028082P05AtanMagnitude_exact q11EdgeS003G028082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P05AtanArgument = N3.frac (149939808770414501533) (40459373065000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40459373065000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459373064999999999 rfl
  have hInt7 : (0 : Int) * 40459373065000000000 ≤ (149939808770414501533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149939808770414501533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P05AtanPositive.lo = N3.frac (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1cedc5187b6a0fd
  have hBridge10 : q11EdgeS003G028082P05AtanPositive.hi = N3.frac (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b70cc40a1ea420d1
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1437321204103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140680983792314049737600307197627082923114283136773638465434973155331063083321093439560329922906529024560264650324978435490948603202785158234662067056772440225656428560384 rfl
  have hInt13 : (261436352776038795252883143940849384991433806701294312850719194010447623251727421850515838288290378701605841285235753332126456347857834315161380255843131367287468285612909 : Int) * 1099511627776 < ((1437321204103 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59310715335129676573630337731842323288363908274915073343206058306108751992428371247826960263753020615822887865036815453683030510715139551627511768207227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P05AtanPositive.lo) = N3.frac (1437321204103) 1099511627776 := root129_rdn_cert (1437321204103 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1437321204105 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140680985332633139508195782782946007691484530867445917488371048075911793065470709882564235603068535078457825751106656692646030943913124079246078460615371359772639003410431 rfl
  have hInt17 : (261436352776220686645039031616395409284900485502727038117598582984597299308260721179771643239980886430411320809411106689127445357966375522620935648650504204109958092303507 : Int) * 1099511627776 ≤ (1437321204105 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59310713794810586803034862146523398519993660544242794320269983385528022010278754804823054583591014561925326764255137196527948170004800630616095374648628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G028082P05AtanPositive.hi) = N3.frac (1437321204105) 1099511627776 := root129_rup_cert (1437321204105 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P05AtanValue.lo = N3.frac (1437321204103) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G028082P05AtanValue.hi = N3.frac (1437321204105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1437321204103 : Int) * 1099511627776 = (1437321204103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P05AtanPositive.lo) = q11EdgeS003G028082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1437321204105 : Int) * 1099511627776 = (1437321204105 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P05AtanPositive.hi) = q11EdgeS003G028082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P05 : EV := ⟨⟨((-380157357945 : Rat) / 1099511627776), ((-380157357941 : Rat) / 1099511627776)⟩, ⟨((225107131495 : Rat) / 549755813888), ((450214262991 : Rat) / 1099511627776)⟩, ⟨((1437321204103 : Rat) / 1099511627776), ((1437321204105 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G028082P05AtU_exact : edge q11EdgeS003G028082P05U q11EdgeS003G028082Y = q11EdgeS003G028082P05 := by
  refine q11Edge082_exact q11EdgeS003G028082P05U q11EdgeS003G028082Y q11EdgeS003G028082P05LogArgument q11EdgeS003G028082P05AtanArgument q11EdgeS003G028082P05LogValue q11EdgeS003G028082P05AtanValue q11EdgeS003G028082P05
    q11EdgeS003G028082P05LogArgument_exact q11EdgeS003G028082P05AtanArgument_exact q11EdgeS003G028082P05LogValue_exact q11EdgeS003G028082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P05U = N3.frac (149939808770414501533) (103121528706189522500) := rfl
  have hBridge5 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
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
  have hInt17 : 0 < (103121528706189522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103121528706189522499 rfl
  have hInt18 : (0 : Int) * 103121528706189522500 ≤ (149939808770414501533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149939808770414501533 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P05LogValue.lo = N3.frac (225107131495) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G028082P05LogValue.hi = N3.frac (450214262991) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (225107131495 : Int) * (549755813888 : Int) = (225107131495 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.lo) = N3.frac (225107131495) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (450214262991 : Int) * (1099511627776 : Int) = (450214262991 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.hi) = N3.frac (450214262991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P05AtanValue.lo = N3.frac (1437321204103) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G028082P05AtanValue.hi = N3.frac (1437321204105) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((225107131495 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-324648682393 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.lo) - (1 : Rat)) = N3.frac (-324648682393) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (56691659943245976565165588480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (149939808770414501533 : Int) * (-324648682393 : Int) * (56691659943245976565165588480000 : Int) = (-48677761355573453363148328608469 : Int) * 103121528706189522500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.lo) - (1 : Rat))) = N3.frac (-48677761355573453363148328608469) (56691659943245976565165588480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (1437321204103 : Int) * (354322874645287353532284928 : Int) = (181728483784494642767796875 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P05AtanValue.lo) = N3.frac (181728483784494642767796875) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (56691659943245976565165588480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (56691659943245976565165588480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-48677761355573453363148328608469 : Int) * 354322874645287353532284928 + (181728483784494642767796875 : Int) * 56691659943245976565165588480000) * (56691659943245976565165588480000 : Int) = (-19601203950054310520300828608469 : Int) * 56691659943245976565165588480000 * 354322874645287353532284928 := rfl
  have hBridge57 : ((q11EdgeS003G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P05AtanValue.lo)) = N3.frac (-19601203950054310520300828608469) (56691659943245976565165588480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((450214262991 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-649297364785 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.hi) - (1 : Rat)) = N3.frac (-649297364785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22676663977298390626066235392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (149939808770414501533 : Int) * (-649297364785 : Int) * (22676663977298390626066235392000 : Int) = (-19471104542199393383505248543081 : Int) * 103121528706189522500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.hi) - (1 : Rat))) = N3.frac (-19471104542199393383505248543081) (22676663977298390626066235392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (1437321204105 : Int) * (354322874645287353532284928 : Int) = (181728483784747513849453125 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P05AtanValue.hi) = N3.frac (181728483784747513849453125) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22676663977298390626066235392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22676663977298390626066235392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19471104542199393383505248543081 : Int) * 354322874645287353532284928 + (181728483784747513849453125 : Int) * 22676663977298390626066235392000) * (22676663977298390626066235392000 : Int) = (-7840481579975552497140248543081 : Int) * 22676663977298390626066235392000 * 354322874645287353532284928 := rfl
  have hBridge77 : ((q11EdgeS003G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P05AtanValue.hi)) = N3.frac (-7840481579975552497140248543081) (22676663977298390626066235392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (56691659943245976565165588480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-380157357945 : Int) * 56691659943245976565165588480000 ≤ (-19601203950054310520300828608469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47203134483410681488589304365056 rfl
  have hInt80 : (-19601203950054310520300828608469 : Int) * 1099511627776 < ((-380157357945 : Int)+1) * 56691659943245976565165588480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9488525459835295076576284114943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P05AtanValue.lo))) = N3.frac (-380157357945) 1099511627776 := root129_rdn_cert (-380157357945 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22676663977298390626066235392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-380157357941 : Int)-1) * 22676663977298390626066235392000 < (-7840481579975552497140248543081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1617594958383062748769911046143 rfl
  have hInt84 : (-7840481579975552497140248543081 : Int) * 1099511627776 ≤ (-380157357941 : Int) * 22676663977298390626066235392000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21059069018915327877296324345856 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P05AtanValue.hi))) = N3.frac (-380157357941) 1099511627776 := root129_rup_cert (-380157357941 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P05.g.lo = N3.frac (-380157357945) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-380157357945 : Int) * 1099511627776 = (-380157357945 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P05AtanValue.lo))) = q11EdgeS003G028082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P05.g.hi = N3.frac (-380157357941) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-380157357941 : Int) * 1099511627776 = (-380157357941 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P05AtanValue.hi))) = q11EdgeS003G028082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P05.l.lo = N3.frac (225107131495) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (225107131495 : Int) * 549755813888 = (225107131495 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.lo) = q11EdgeS003G028082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P05.l.hi = N3.frac (450214262991) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (450214262991 : Int) * 1099511627776 = (450214262991 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P05LogValue.hi) = q11EdgeS003G028082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P05.a.lo = N3.frac (1437321204103) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1437321204103 : Int) * 1099511627776 = (1437321204103 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G028082P05AtanValue.lo = q11EdgeS003G028082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P05.a.hi = N3.frac (1437321204105) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1437321204105 : Int) * 1099511627776 = (1437321204105 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G028082P05AtanValue.hi = q11EdgeS003G028082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P05_exact : edge (q11EdgeS003G028082X - pinnedEdge 5) q11EdgeS003G028082Y = q11EdgeS003G028082P05 := by
  rw [q11EdgeS003G028082P05U_exact]
  exact q11EdgeS003G028082P05AtU_exact

end Li2Lean.P0.Q11Data
end
