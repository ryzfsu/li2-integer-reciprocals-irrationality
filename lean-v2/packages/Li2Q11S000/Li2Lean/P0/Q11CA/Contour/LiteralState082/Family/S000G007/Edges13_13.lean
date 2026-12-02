/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082F04U : Rat := ((34532719699480182806669 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082F04LogArgument : Rat := ((1192513068175714205016992445273082518230875561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082F04AtanArgument : Rat := ((34532719699480182806669 : Rat) / 65866021950000000000)
theorem q11EdgeS000G007082F04U_exact : q11EdgeS000G007082X + frequencyEdge 4 = q11EdgeS000G007082F04U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 2 + (9 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (34532719699480182806669 : Int) * 5000165455763525405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G007082X + frequencyEdge 4) = N3.frac (34532719699480182806669) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082F04U = N3.frac (34532719699480182806669) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34532719699480182806669 : Int) * 5000165455763525405000 = (34532719699480182806669 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X + frequencyEdge 4) = q11EdgeS000G007082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082F04LogArgument_exact : q11EdgeS000G007082F04U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082F04LogArgument := by
  have hBridge1 : q11EdgeS000G007082F04U = N3.frac (34532719699480182806669) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34532719699480182806669 : Int) * (34532719699480182806669 : Int) * (25001654585010863733774739594080414025000000 : Int) = (1192508729842866687135189945273082518230875561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082F04U * q11EdgeS000G007082F04U) = N3.frac (1192508729842866687135189945273082518230875561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04U ^ 2) = (q11EdgeS000G007082F04U * q11EdgeS000G007082F04U) := pow_two q11EdgeS000G007082F04U
  have hBridge8 : (q11EdgeS000G007082F04U ^ 2) = N3.frac (1192508729842866687135189945273082518230875561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1192508729842866687135189945273082518230875561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (1192513068175714205016992445273082518230875561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082F04U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (1192513068175714205016992445273082518230875561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082F04LogArgument = N3.frac (1192513068175714205016992445273082518230875561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192513068175714205016992445273082518230875561 : Int) * 25001654585010863733774739594080414025000000 = (1192513068175714205016992445273082518230875561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082F04U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082F04AtanArgument_exact : q11EdgeS000G007082F04U / q11EdgeS000G007082Y = q11EdgeS000G007082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G007082F04U = N3.frac (34532719699480182806669) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34532719699480182806669 : Int) * 1000033091152705081 * (65866021950000000000 : Int) = (34532719699480182806669 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082F04U / q11EdgeS000G007082Y) = N3.frac (34532719699480182806669) (65866021950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082F04AtanArgument = N3.frac (34532719699480182806669) (65866021950000000000) := rfl
  have hInt10 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34532719699480182806669 : Int) * 65866021950000000000 = (34532719699480182806669 : Int) * 65866021950000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082F04U / q11EdgeS000G007082Y) = q11EdgeS000G007082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082F04LogK : Int := 6
def q11EdgeS000G007082F04LogDown : Rat := ((102429313437 : Rat) / 137438953472)
def q11EdgeS000G007082F04LogUp : Rat := ((819434507497 : Rat) / 1099511627776)
def q11EdgeS000G007082F04LogY : Rat := ((-35009640035 : Rat) / 239868266909)
theorem q11EdgeS000G007082F04LogK_exact : logRed q11EdgeS000G007082F04LogArgument = q11EdgeS000G007082F04LogK := by
  have hBridge1 : q11EdgeS000G007082F04LogArgument = N3.frac (1192513068175714205016992445273082518230875561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5637666641955294943850702425304102712817959 : Int) * 1192513068175714205016992445273082518230875561 + (268901848943253174153066805026489018972264487 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082F04LogArgument.num = (1192513068175714205016992445273082518230875561 : Int) ∧ q11EdgeS000G007082F04LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-5637666641955294943850702425304102712817959) (268901848943253174153066805026489018972264487) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192513068175714205016992445273082518230875561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192513068175714205016992445273082518230875561 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192513068175714205016992445273082518230875561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800052946720347639480791667010573248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1192513068175714205016992445273082518230875561 : Int) * 1 * (800052946720347639480791667010573248800000000 : Int) = (1192513068175714205016992445273082518230875561 : Int) * 25001654585010863733774739594080414025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192513068175714205016992445273082518230875561) (800052946720347639480791667010573248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800052946720347639480791667010573248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800052946720347639480791667010573248799999999 rfl
  have hInt41 : (4 : Int) * 800052946720347639480791667010573248800000000 < (1192513068175714205016992445273082518230875561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377327417645752057127810667776954559492626682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G007082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G007082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192513068175714205016992445273082518230875561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G007082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G007082F04LogDown_exact : rdn (q11EdgeS000G007082F04LogArgument / pow2z q11EdgeS000G007082F04LogK) = q11EdgeS000G007082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogArgument = N3.frac (1192513068175714205016992445273082518230875561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600105893440695278961583334021146497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192513068175714205016992445273082518230875561 : Int) * 1 * (1600105893440695278961583334021146497600000000 : Int) = (1192513068175714205016992445273082518230875561 : Int) * 25001654585010863733774739594080414025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F04LogArgument / pow2z q11EdgeS000G007082F04LogK) = N3.frac (1192513068175714205016992445273082518230875561) (1600105893440695278961583334021146497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600105893440695278961583334021146497600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819434507496 : Int) * 1600105893440695278961583334021146497600000000 ≤ (1192513068175714205016992445273082518230875561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1008395549901779624121714947077837847207182336 rfl
  have hInt18 : (1192513068175714205016992445273082518230875561 : Int) * 1099511627776 < ((819434507496 : Int)+1) * 1600105893440695278961583334021146497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591710343538915654839868386943308650392817663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082F04LogArgument / pow2z q11EdgeS000G007082F04LogK)) = N3.frac (819434507496) 1099511627776 := root129_rdn_cert (819434507496 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F04LogDown = N3.frac (102429313437) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819434507496 : Int) * 137438953472 = (102429313437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082F04LogArgument / pow2z q11EdgeS000G007082F04LogK)) = q11EdgeS000G007082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F04LogUp_exact : rup (q11EdgeS000G007082F04LogArgument / pow2z q11EdgeS000G007082F04LogK) = q11EdgeS000G007082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogArgument = N3.frac (1192513068175714205016992445273082518230875561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600105893440695278961583334021146497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192513068175714205016992445273082518230875561 : Int) * 1 * (1600105893440695278961583334021146497600000000 : Int) = (1192513068175714205016992445273082518230875561 : Int) * 25001654585010863733774739594080414025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F04LogArgument / pow2z q11EdgeS000G007082F04LogK) = N3.frac (1192513068175714205016992445273082518230875561) (1600105893440695278961583334021146497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600105893440695278961583334021146497600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819434507497 : Int)-1) * 1600105893440695278961583334021146497600000000 < (1192513068175714205016992445273082518230875561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008395549901779624121714947077837847207182335 rfl
  have hInt18 : (1192513068175714205016992445273082518230875561 : Int) * 1099511627776 ≤ (819434507497 : Int) * 1600105893440695278961583334021146497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591710343538915654839868386943308650392817664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082F04LogArgument / pow2z q11EdgeS000G007082F04LogK)) = N3.frac (819434507497) 1099511627776 := root129_rup_cert (819434507497 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F04LogUp = N3.frac (819434507497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819434507497 : Int) * 1099511627776 = (819434507497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082F04LogArgument / pow2z q11EdgeS000G007082F04LogK)) = q11EdgeS000G007082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F04LogY_exact : logCoordinate q11EdgeS000G007082F04LogDown = q11EdgeS000G007082F04LogY := by
  have hBridge1 : q11EdgeS000G007082F04LogDown = N3.frac (102429313437) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102429313437 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35009640035 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082F04LogDown - (1 : Rat)) = N3.frac (-35009640035) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102429313437 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239868266909 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082F04LogDown + (1 : Rat)) = N3.frac (239868266909) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35009640035 : Int) * 137438953472 * (239868266909 : Int) = (-35009640035 : Int) * 137438953472 * (239868266909 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082F04LogDown - (1 : Rat)) / (q11EdgeS000G007082F04LogDown + (1 : Rat))) = N3.frac (-35009640035) (239868266909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082F04LogDown = ((q11EdgeS000G007082F04LogDown - (1 : Rat)) / (q11EdgeS000G007082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082F04LogDown = N3.frac (-35009640035) (239868266909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt23 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35009640035 : Int) * 239868266909 = (-35009640035 : Int) * 239868266909 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082F04LogDown = q11EdgeS000G007082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082F04LogH0 : Rat := ((440122831784144748955407617123988454600788136887021965975392988782669957851716900140338856818003708907013881064443868 : Rat) / 436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893)
def q11EdgeS000G007082F04LogH1 : Rat := ((2564453930578657996022507349205674354514723766850294838285687314492095858279941709609064495911 : Rat) / 7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053)
def q11EdgeS000G007082F04LogH2 : Rat := ((134041167986333419145794871529543432491428669167885796682978038294792288 : Rat) / 659994053628227100780085824862899556278533435870256407859992405013892065)
def q11EdgeS000G007082F04LogH3 : Rat := ((333262477413203829716593952800850778345277143839 : Rat) / 2294163805773216191880616892690281930995745643973)
def q11EdgeS000G007082F04LogH4 : Rat := ((643935714227622381768116 : Rat) / 5696141761522799177013819)
def q11EdgeS000G007082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F04LogP1 : Rat := ((1225674895380274801225 : Rat) / 57536785469927264414281)
def q11EdgeS000G007082F04LogP2 : Rat := ((1502278949165447579269804417196713261500625 : Rat) / 3310481682212433177316907493059569885996746961)
def q11EdgeS000G007082F04LogP3 : Rat := ((1841305593850349128127914163563100026528993196549846617088265625 : Rat) / 190474474351580692865825634881067693009677759269915269223663031750041)
def q11EdgeS000G007082F04LogP4 : Rat := ((2256842041105641432027444836089910065813240950970052729183135453771463273826875390625 : Rat) / 10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521)
def q11EdgeS000G007082F04LogP5 : Rat := ((2766154632621962904685559161383153664263830448695176397589169755590001193449305115614283643607766103515625 : Rat) / 630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401)
def q11EdgeS000G007082F04LogP6 : Rat := ((3390406289944586860972297577293209553438392093243821727956244658529483473850621271839947240333763496454784799615072070556640625 : Rat) / 36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681)
theorem q11EdgeS000G007082F04LogH6_exact : hsum (q11EdgeS000G007082F04LogY ^ 2) 6 0 = q11EdgeS000G007082F04LogH6 := by
  have hBridge1 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt2 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge6 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge8 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082F04LogH5_exact : hsum (q11EdgeS000G007082F04LogY ^ 2) 5 1 = q11EdgeS000G007082F04LogH5 := by
  have hBridge1 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt2 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge6 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge8 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1225674895380274801225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57536785469927264414281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH6)) = q11EdgeS000G007082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 5 0 q11EdgeS000G007082F04LogH6 q11EdgeS000G007082F04LogH5 q11EdgeS000G007082F04LogH6_exact hBridge32
theorem q11EdgeS000G007082F04LogH4_exact : hsum (q11EdgeS000G007082F04LogY ^ 2) 4 2 = q11EdgeS000G007082F04LogH4 := by
  have hBridge1 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt2 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge6 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge8 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogH4 = N3.frac (643935714227622381768116) (5696141761522799177013819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (632904640169199908557091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1225674895380274801225 : Int) * (1 : Int) * (632904640169199908557091 : Int) = (1225674895380274801225 : Int) * 57536785469927264414281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH5) = N3.frac (1225674895380274801225) (632904640169199908557091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (632904640169199908557091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5696141761522799177013819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 632904640169199908557091 + (1225674895380274801225 : Int) * 9) * (5696141761522799177013819 : Int) = (643935714227622381768116 : Int) * 9 * 632904640169199908557091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH5)) = N3.frac (643935714227622381768116) (5696141761522799177013819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5696141761522799177013819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5696141761522799177013819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (643935714227622381768116 : Int) * 5696141761522799177013819 = (643935714227622381768116 : Int) * 5696141761522799177013819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH5)) = q11EdgeS000G007082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 4 1 q11EdgeS000G007082F04LogH5 q11EdgeS000G007082F04LogH4 q11EdgeS000G007082F04LogH5_exact hBridge32
theorem q11EdgeS000G007082F04LogH3_exact : hsum (q11EdgeS000G007082F04LogY ^ 2) 3 3 = q11EdgeS000G007082F04LogH3 := by
  have hBridge1 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt2 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge6 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge8 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogH3 = N3.frac (333262477413203829716593952800850778345277143839) (2294163805773216191880616892690281930995745643973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F04LogH4 = N3.frac (643935714227622381768116) (5696141761522799177013819) := rfl
  have hInt19 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5696141761522799177013819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (327737686539030884554373841812897418713677949139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1225674895380274801225 : Int) * (643935714227622381768116 : Int) * (327737686539030884554373841812897418713677949139 : Int) = (789255839167563594602872998279051375942742100 : Int) * 57536785469927264414281 * 5696141761522799177013819 := rfl
  have hBridge23 : ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH4) = N3.frac (789255839167563594602872998279051375942742100) (327737686539030884554373841812897418713677949139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327737686539030884554373841812897418713677949139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2294163805773216191880616892690281930995745643973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 327737686539030884554373841812897418713677949139 + (789255839167563594602872998279051375942742100 : Int) * 7) * (2294163805773216191880616892690281930995745643973 : Int) = (333262477413203829716593952800850778345277143839 : Int) * 7 * 327737686539030884554373841812897418713677949139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH4)) = N3.frac (333262477413203829716593952800850778345277143839) (2294163805773216191880616892690281930995745643973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2294163805773216191880616892690281930995745643973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2294163805773216191880616892690281930995745643973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333262477413203829716593952800850778345277143839 : Int) * 2294163805773216191880616892690281930995745643973 = (333262477413203829716593952800850778345277143839 : Int) * 2294163805773216191880616892690281930995745643973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH4)) = q11EdgeS000G007082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 3 2 q11EdgeS000G007082F04LogH4 q11EdgeS000G007082F04LogH3 q11EdgeS000G007082F04LogH4_exact hBridge32
theorem q11EdgeS000G007082F04LogH2_exact : hsum (q11EdgeS000G007082F04LogY ^ 2) 2 4 = q11EdgeS000G007082F04LogH2 := by
  have hBridge1 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt2 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge6 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge8 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogH2 = N3.frac (134041167986333419145794871529543432491428669167885796682978038294792288) (659994053628227100780085824862899556278533435870256407859992405013892065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F04LogH3 = N3.frac (333262477413203829716593952800850778345277143839) (2294163805773216191880616892690281930995745643973) := rfl
  have hInt19 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2294163805773216191880616892690281930995745643973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131998810725645420156017164972579911255706687174051281571998481002778413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1225674895380274801225 : Int) * (333262477413203829716593952800850778345277143839 : Int) * (131998810725645420156017164972579911255706687174051281571998481002778413 : Int) = (408471452137599797955541311392704247144396398766903022195911458402775 : Int) * 57536785469927264414281 * 2294163805773216191880616892690281930995745643973 := rfl
  have hBridge23 : ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH3) = N3.frac (408471452137599797955541311392704247144396398766903022195911458402775) (131998810725645420156017164972579911255706687174051281571998481002778413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131998810725645420156017164972579911255706687174051281571998481002778413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (659994053628227100780085824862899556278533435870256407859992405013892065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131998810725645420156017164972579911255706687174051281571998481002778413 + (408471452137599797955541311392704247144396398766903022195911458402775 : Int) * 5) * (659994053628227100780085824862899556278533435870256407859992405013892065 : Int) = (134041167986333419145794871529543432491428669167885796682978038294792288 : Int) * 5 * 131998810725645420156017164972579911255706687174051281571998481002778413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH3)) = N3.frac (134041167986333419145794871529543432491428669167885796682978038294792288) (659994053628227100780085824862899556278533435870256407859992405013892065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (659994053628227100780085824862899556278533435870256407859992405013892065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (659994053628227100780085824862899556278533435870256407859992405013892065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134041167986333419145794871529543432491428669167885796682978038294792288 : Int) * 659994053628227100780085824862899556278533435870256407859992405013892065 = (134041167986333419145794871529543432491428669167885796682978038294792288 : Int) * 659994053628227100780085824862899556278533435870256407859992405013892065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH3)) = q11EdgeS000G007082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 2 3 q11EdgeS000G007082F04LogH3 q11EdgeS000G007082F04LogH2 q11EdgeS000G007082F04LogH3_exact hBridge32
theorem q11EdgeS000G007082F04LogH1_exact : hsum (q11EdgeS000G007082F04LogY ^ 2) 1 5 = q11EdgeS000G007082F04LogH1 := by
  have hBridge1 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt2 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge6 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge8 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogH1 = N3.frac (2564453930578657996022507349205674354514723766850294838285687314492095858279941709609064495911) (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F04LogH2 = N3.frac (134041167986333419145794871529543432491428669167885796682978038294792288) (659994053628227100780085824862899556278533435870256407859992405013892065) := rfl
  have hInt19 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (659994053628227100780085824862899556278533435870256407859992405013892065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1225674895380274801225 : Int) * (134041167986333419145794871529543432491428669167885796682978038294792288 : Int) * (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 : Int) = (32858178909659810691696578667150678016478592597604080981096902572279150898960467054372590560 : Int) * 57536785469927264414281 * 659994053628227100780085824862899556278533435870256407859992405013892065 := rfl
  have hBridge23 : ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH2) = N3.frac (32858178909659810691696578667150678016478592597604080981096902572279150898960467054372590560) (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 + (32858178909659810691696578667150678016478592597604080981096902572279150898960467054372590560 : Int) * 3) * (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 : Int) = (2564453930578657996022507349205674354514723766850294838285687314492095858279941709609064495911 : Int) * 3 * 7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH2)) = N3.frac (2564453930578657996022507349205674354514723766850294838285687314492095858279941709609064495911) (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2564453930578657996022507349205674354514723766850294838285687314492095858279941709609064495911 : Int) * 7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 = (2564453930578657996022507349205674354514723766850294838285687314492095858279941709609064495911 : Int) * 7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH2)) = q11EdgeS000G007082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 1 4 q11EdgeS000G007082F04LogH2 q11EdgeS000G007082F04LogH1 q11EdgeS000G007082F04LogH2_exact hBridge32
theorem q11EdgeS000G007082F04LogH0_exact : hsum (q11EdgeS000G007082F04LogY ^ 2) 0 6 = q11EdgeS000G007082F04LogH0 := by
  have hBridge1 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt2 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge6 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge8 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F04LogH0 = N3.frac (440122831784144748955407617123988454600788136887021965975392988782669957851716900140338856818003708907013881064443868) (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F04LogH1 = N3.frac (2564453930578657996022507349205674354514723766850294838285687314492095858279941709609064495911) (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053) := rfl
  have hInt19 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1225674895380274801225 : Int) * (2564453930578657996022507349205674354514723766850294838285687314492095858279941709609064495911 : Int) * (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 : Int) = (3143186803069531137217266231539109070719316305693406368409630893154664832708188249872261221100116527985760350290975 : Int) * 57536785469927264414281 * 7594787255006994555992432311615571029494735522758072271913771235759450122142943727664075716053 := rfl
  have hBridge23 : ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH1) = N3.frac (3143186803069531137217266231539109070719316305693406368409630893154664832708188249872261221100116527985760350290975) (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 + (3143186803069531137217266231539109070719316305693406368409630893154664832708188249872261221100116527985760350290975 : Int) * 1) * (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 : Int) = (440122831784144748955407617123988454600788136887021965975392988782669957851716900140338856818003708907013881064443868 : Int) * 1 * 436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH1)) = N3.frac (440122831784144748955407617123988454600788136887021965975392988782669957851716900140338856818003708907013881064443868) (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (440122831784144748955407617123988454600788136887021965975392988782669957851716900140338856818003708907013881064443868 : Int) * 436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 = (440122831784144748955407617123988454600788136887021965975392988782669957851716900140338856818003708907013881064443868 : Int) * 436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F04LogY ^ 2) * q11EdgeS000G007082F04LogH1)) = q11EdgeS000G007082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 0 5 q11EdgeS000G007082F04LogH1 q11EdgeS000G007082F04LogH0 q11EdgeS000G007082F04LogH1_exact hBridge32
theorem q11EdgeS000G007082F04LogP0_exact : (q11EdgeS000G007082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F04LogP0 := by
  have hBridge1 : q11EdgeS000G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082F04LogP1_exact : (q11EdgeS000G007082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F04LogP1 := by
  have hBridge1 : q11EdgeS000G007082F04LogP1 = N3.frac (1225674895380274801225) (57536785469927264414281) := rfl
  have hBridge2 : q11EdgeS000G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt4 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge8 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge10 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1225674895380274801225 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 1 * 57536785469927264414281 := rfl
  have hBridge15 : (q11EdgeS000G007082F04LogP0 * (q11EdgeS000G007082F04LogY ^ 2)) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225674895380274801225 : Int) * 57536785469927264414281 = (1225674895380274801225 : Int) * 57536785469927264414281 := rfl
  have hBridge19 : (q11EdgeS000G007082F04LogP0 * (q11EdgeS000G007082F04LogY ^ 2)) = q11EdgeS000G007082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 0 q11EdgeS000G007082F04LogP0 q11EdgeS000G007082F04LogP1 q11EdgeS000G007082F04LogP0_exact hBridge19
theorem q11EdgeS000G007082F04LogP2_exact : (q11EdgeS000G007082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F04LogP2 := by
  have hBridge1 : q11EdgeS000G007082F04LogP2 = N3.frac (1502278949165447579269804417196713261500625) (3310481682212433177316907493059569885996746961) := rfl
  have hBridge2 : q11EdgeS000G007082F04LogP1 = N3.frac (1225674895380274801225) (57536785469927264414281) := rfl
  have hBridge3 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt4 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge8 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge10 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge9.trans hBridge8
  have hInt11 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3310481682212433177316907493059569885996746961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1225674895380274801225 : Int) * (1225674895380274801225 : Int) * (3310481682212433177316907493059569885996746961 : Int) = (1502278949165447579269804417196713261500625 : Int) * 57536785469927264414281 * 57536785469927264414281 := rfl
  have hBridge15 : (q11EdgeS000G007082F04LogP1 * (q11EdgeS000G007082F04LogY ^ 2)) = N3.frac (1502278949165447579269804417196713261500625) (3310481682212433177316907493059569885996746961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3310481682212433177316907493059569885996746961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3310481682212433177316907493059569885996746961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1502278949165447579269804417196713261500625 : Int) * 3310481682212433177316907493059569885996746961 = (1502278949165447579269804417196713261500625 : Int) * 3310481682212433177316907493059569885996746961 := rfl
  have hBridge19 : (q11EdgeS000G007082F04LogP1 * (q11EdgeS000G007082F04LogY ^ 2)) = q11EdgeS000G007082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 1 q11EdgeS000G007082F04LogP1 q11EdgeS000G007082F04LogP2 q11EdgeS000G007082F04LogP1_exact hBridge19
theorem q11EdgeS000G007082F04LogP3_exact : (q11EdgeS000G007082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F04LogP3 := by
  have hBridge1 : q11EdgeS000G007082F04LogP3 = N3.frac (1841305593850349128127914163563100026528993196549846617088265625) (190474474351580692865825634881067693009677759269915269223663031750041) := rfl
  have hBridge2 : q11EdgeS000G007082F04LogP2 = N3.frac (1502278949165447579269804417196713261500625) (3310481682212433177316907493059569885996746961) := rfl
  have hBridge3 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt4 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge8 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge10 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge9.trans hBridge8
  have hInt11 : (3310481682212433177316907493059569885996746961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (190474474351580692865825634881067693009677759269915269223663031750041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1502278949165447579269804417196713261500625 : Int) * (1225674895380274801225 : Int) * (190474474351580692865825634881067693009677759269915269223663031750041 : Int) = (1841305593850349128127914163563100026528993196549846617088265625 : Int) * 3310481682212433177316907493059569885996746961 * 57536785469927264414281 := rfl
  have hBridge15 : (q11EdgeS000G007082F04LogP2 * (q11EdgeS000G007082F04LogY ^ 2)) = N3.frac (1841305593850349128127914163563100026528993196549846617088265625) (190474474351580692865825634881067693009677759269915269223663031750041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190474474351580692865825634881067693009677759269915269223663031750041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (190474474351580692865825634881067693009677759269915269223663031750041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1841305593850349128127914163563100026528993196549846617088265625 : Int) * 190474474351580692865825634881067693009677759269915269223663031750041 = (1841305593850349128127914163563100026528993196549846617088265625 : Int) * 190474474351580692865825634881067693009677759269915269223663031750041 := rfl
  have hBridge19 : (q11EdgeS000G007082F04LogP2 * (q11EdgeS000G007082F04LogY ^ 2)) = q11EdgeS000G007082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 2 q11EdgeS000G007082F04LogP2 q11EdgeS000G007082F04LogP3 q11EdgeS000G007082F04LogP2_exact hBridge19
theorem q11EdgeS000G007082F04LogP4_exact : (q11EdgeS000G007082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F04LogP4 := by
  have hBridge1 : q11EdgeS000G007082F04LogP4 = N3.frac (2256842041105641432027444836089910065813240950970052729183135453771463273826875390625) (10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521) := rfl
  have hBridge2 : q11EdgeS000G007082F04LogP3 = N3.frac (1841305593850349128127914163563100026528993196549846617088265625) (190474474351580692865825634881067693009677759269915269223663031750041) := rfl
  have hBridge3 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt4 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge8 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge10 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge9.trans hBridge8
  have hInt11 : (190474474351580692865825634881067693009677759269915269223663031750041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1841305593850349128127914163563100026528993196549846617088265625 : Int) * (1225674895380274801225 : Int) * (10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521 : Int) = (2256842041105641432027444836089910065813240950970052729183135453771463273826875390625 : Int) * 190474474351580692865825634881067693009677759269915269223663031750041 * 57536785469927264414281 := rfl
  have hBridge15 : (q11EdgeS000G007082F04LogP3 * (q11EdgeS000G007082F04LogY ^ 2)) = N3.frac (2256842041105641432027444836089910065813240950970052729183135453771463273826875390625) (10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2256842041105641432027444836089910065813240950970052729183135453771463273826875390625 : Int) * 10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521 = (2256842041105641432027444836089910065813240950970052729183135453771463273826875390625 : Int) * 10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521 := rfl
  have hBridge19 : (q11EdgeS000G007082F04LogP3 * (q11EdgeS000G007082F04LogY ^ 2)) = q11EdgeS000G007082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 3 q11EdgeS000G007082F04LogP3 q11EdgeS000G007082F04LogP4 q11EdgeS000G007082F04LogP3_exact hBridge19
theorem q11EdgeS000G007082F04LogP5_exact : (q11EdgeS000G007082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F04LogP5 := by
  have hBridge1 : q11EdgeS000G007082F04LogP5 = N3.frac (2766154632621962904685559161383153664263830448695176397589169755590001193449305115614283643607766103515625) (630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401) := rfl
  have hBridge2 : q11EdgeS000G007082F04LogP4 = N3.frac (2256842041105641432027444836089910065813240950970052729183135453771463273826875390625) (10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521) := rfl
  have hBridge3 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt4 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge8 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge10 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge9.trans hBridge8
  have hInt11 : (10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2256842041105641432027444836089910065813240950970052729183135453771463273826875390625 : Int) * (1225674895380274801225 : Int) * (630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401 : Int) = (2766154632621962904685559161383153664263830448695176397589169755590001193449305115614283643607766103515625 : Int) * 10959288968264061408358488184149453145014048373388271676643248536449422975675243474262735521 * 57536785469927264414281 := rfl
  have hBridge15 : (q11EdgeS000G007082F04LogP4 * (q11EdgeS000G007082F04LogY ^ 2)) = N3.frac (2766154632621962904685559161383153664263830448695176397589169755590001193449305115614283643607766103515625) (630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2766154632621962904685559161383153664263830448695176397589169755590001193449305115614283643607766103515625 : Int) * 630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401 = (2766154632621962904685559161383153664263830448695176397589169755590001193449305115614283643607766103515625 : Int) * 630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401 := rfl
  have hBridge19 : (q11EdgeS000G007082F04LogP4 * (q11EdgeS000G007082F04LogY ^ 2)) = q11EdgeS000G007082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 4 q11EdgeS000G007082F04LogP4 q11EdgeS000G007082F04LogP5 q11EdgeS000G007082F04LogP4_exact hBridge19
theorem q11EdgeS000G007082F04LogP6_exact : (q11EdgeS000G007082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F04LogP6 := by
  have hBridge1 : q11EdgeS000G007082F04LogP6 = N3.frac (3390406289944586860972297577293209553438392093243821727956244658529483473850621271839947240333763496454784799615072070556640625) (36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681) := rfl
  have hBridge2 : q11EdgeS000G007082F04LogP5 = N3.frac (2766154632621962904685559161383153664263830448695176397589169755590001193449305115614283643607766103515625) (630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401) := rfl
  have hBridge3 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hInt4 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge8 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge10 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge9.trans hBridge8
  have hInt11 : (630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2766154632621962904685559161383153664263830448695176397589169755590001193449305115614283643607766103515625 : Int) * (1225674895380274801225 : Int) * (36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681 : Int) = (3390406289944586860972297577293209553438392093243821727956244658529483473850621271839947240333763496454784799615072070556640625 : Int) * 630562258269949809261457937795742201342090650189507301020178005612576180402609973867917165363497247300184878375401 * 57536785469927264414281 := rfl
  have hBridge15 : (q11EdgeS000G007082F04LogP5 * (q11EdgeS000G007082F04LogY ^ 2)) = N3.frac (3390406289944586860972297577293209553438392093243821727956244658529483473850621271839947240333763496454784799615072070556640625) (36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3390406289944586860972297577293209553438392093243821727956244658529483473850621271839947240333763496454784799615072070556640625 : Int) * 36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681 = (3390406289944586860972297577293209553438392093243821727956244658529483473850621271839947240333763496454784799615072070556640625 : Int) * 36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681 := rfl
  have hBridge19 : (q11EdgeS000G007082F04LogP5 * (q11EdgeS000G007082F04LogY ^ 2)) = q11EdgeS000G007082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04LogY ^ 2) 5 q11EdgeS000G007082F04LogP5 q11EdgeS000G007082F04LogP6 q11EdgeS000G007082F04LogP5_exact hBridge19
def q11EdgeS000G007082F04LogPositive : QI := ⟨((4249476294585 : Rat) / 1099511627776), ((4249476294649 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082F04LogPositive_exact : logPos q11EdgeS000G007082F04LogArgument q11EdgeS000G007082F04LogK = q11EdgeS000G007082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082F04LogArgument q11EdgeS000G007082F04LogK q11EdgeS000G007082F04LogDown q11EdgeS000G007082F04LogUp q11EdgeS000G007082F04LogY q11EdgeS000G007082F04LogH0 q11EdgeS000G007082F04LogP6 q11EdgeS000G007082F04LogPositive
    q11EdgeS000G007082F04LogDown_exact q11EdgeS000G007082F04LogUp_exact q11EdgeS000G007082F04LogY_exact q11EdgeS000G007082F04LogH0_exact q11EdgeS000G007082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F04LogDown = N3.frac (102429313437) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G007082F04LogUp = N3.frac (819434507497) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082F04LogY = N3.frac (-35009640035) (239868266909) := rfl
  have hBridge7 : q11EdgeS000G007082F04LogH0 = N3.frac (440122831784144748955407617123988454600788136887021965975392988782669957851716900140338856818003708907013881064443868) (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893) := rfl
  have hBridge8 : q11EdgeS000G007082F04LogP6 = N3.frac (3390406289944586860972297577293209553438392093243821727956244658529483473850621271839947240333763496454784799615072070556640625) (36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102429313437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102429313436 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239868266909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239868266908 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35009640035 : Int) * 1 < (0 : Int) * 239868266909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35009640034 rfl
  have hBridge16 : q11EdgeS000G007082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082F04LogY) = N3.frac (35009640035) (239868266909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35009640035) (239868266909))
  have hInt18 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35009640035 : Int) * (440122831784144748955407617123988454600788136887021965975392988782669957851716900140338856818003708907013881064443868 : Int) * (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 : Int) = (-15408541911947764481264262942207937759069532299712944491936526204944068070597230580639304360121715356129479262814482456143055380 : Int) * 239868266909 * 436979644981075217818190350892449345530068820581328559606983357889515293019008711890466595596903592379028120714152893 := rfl
  have hBridge22 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0) = N3.frac (-15408541911947764481264262942207937759069532299712944491936526204944068070597230580639304360121715356129479262814482456143055380) (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15408541911947764481264262942207937759069532299712944491936526204944068070597230580639304360121715356129479262814482456143055380 : Int) * (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 : Int) = (-30817083823895528962528525884415875518139064599425888983873052409888136141194461161278608720243430712258958525628964912286110760 : Int) * 1 * 104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) = N3.frac (-30817083823895528962528525884415875518139064599425888983873052409888136141194461161278608720243430712258958525628964912286110760) (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8702546745331286161603891349623668621655517654812193299643766684356151847533150435555387734390741298657156915112758873544769734002781638622638174029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35009640035 : Int) * (3390406289944586860972297577293209553438392093243821727956244658529483473850621271839947240333763496454784799615072070556640625 : Int) * (8702546745331286161603891349623668621655517654812193299643766684356151847533150435555387734390741298657156915112758873544769734002781638622638174029 : Int) = (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875 : Int) * 239868266909 * 36280525379510971207956364355388859244127960644447553032467166698255522132381116296646564413564461447880985886598866323677848431103501681 := rfl
  have hBridge32 : ((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) = N3.frac (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875) (8702546745331286161603891349623668621655517654812193299643766684356151847533150435555387734390741298657156915112758873544769734002781638622638174029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239868266909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35009640035 : Int) * (-35009640035 : Int) * (57536785469927264414281 : Int) = (1225674895380274801225 : Int) * 239868266909 * 239868266909 := rfl
  have hBridge37 : (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) = N3.frac (1225674895380274801225) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082F04LogY ^ 2) = (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogY) := pow_two q11EdgeS000G007082F04LogY
  have hBridge39 : (q11EdgeS000G007082F04LogY ^ 2) = N3.frac (1225674895380274801225) (57536785469927264414281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57536785469927264414281 - (1225674895380274801225 : Int) * 1) * (57536785469927264414281 : Int) = (56311110574546989613056 : Int) * 1 * 57536785469927264414281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2)) = N3.frac (56311110574546989613056) (57536785469927264414281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8702546745331286161603891349623668621655517654812193299643766684356151847533150435555387734390741298657156915112758873544769734002781638622638174029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57536785469927264414281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8517161117953807312119217257186128187248028185739699468835354745203081558234633698549112924005221458209096459076512251171937316748967112793080725504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56311110574546989613056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875 : Int) * 57536785469927264414281 * (8517161117953807312119217257186128187248028185739699468835354745203081558234633698549112924005221458209096459076512251171937316748967112793080725504 : Int) = (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875 : Int) * 8702546745331286161603891349623668621655517654812193299643766684356151847533150435555387734390741298657156915112758873544769734002781638622638174029 * (56311110574546989613056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))) = N3.frac (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875) (8517161117953807312119217257186128187248028185739699468835354745203081558234633698549112924005221458209096459076512251171937316748967112793080725504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8517161117953807312119217257186128187248028185739699468835354745203081558234633698549112924005221458209096459076512251171937316748967112793080725504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875 : Int) * (4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752 : Int) = (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875 : Int) * 1 * 8517161117953807312119217257186128187248028185739699468835354745203081558234633698549112924005221458209096459076512251171937316748967112793080725504 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2)))) = N3.frac (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875) (4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G007082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G007082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G007082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819434507497 : Int) * 137438953472 - (102429313437 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G007082F04LogUp - q11EdgeS000G007082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819434507496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102429313437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (819434507496 : Int) = (1 : Int) * 1099511627776 * (102429313437 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082F04LogUp - q11EdgeS000G007082F04LogDown) / q11EdgeS000G007082F04LogDown) = N3.frac (1) (819434507496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30817083823895528962528525884415875518139064599425888983873052409888136141194461161278608720243430712258958525628964912286110760 : Int) * 4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752 - (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875 : Int) * 104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737) * (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) = (-26293094166014824367170408710820551797074378755663825307854688160385164425621702564497841340561424978233946503746004247769099085480844392486127951535 : Int) * 104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 * 4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) = N3.frac (-26293094166014824367170408710820551797074378755663825307854688160385164425621702564497841340561424978233946503746004247769099085480844392486127951535) (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26293094166014824367170408710820551797074378755663825307854688160385164425621702564497841340561424978233946503746004247769099085480844392486127951535 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792) * (42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 : Int) = (164812382410481927482510274882017147360343831017040867894550120800878198212049898853504051370313554798908414137834704435269421507349290651992966750205714937933328517 : Int) * 89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) + ((q11EdgeS000G007082F04LogK : Rat) * L2.lo)) = N3.frac (164812382410481927482510274882017147360343831017040867894550120800878198212049898853504051370313554798908414137834704435269421507349290651992966750205714937933328517) (42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30817083823895528962528525884415875518139064599425888983873052409888136141194461161278608720243430712258958525628964912286110760 : Int) * 4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752 + (118696903783359826099430728287937856115701203733656354183459821725508708853991586088230435017476693267705014487913279750770110360107421875 : Int) * 104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737) * (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) = (-26293094161029554408269296014644461208980988798804374751041121284679851913150336792630194724855746707499925386502393639276741335948499757361616232785 : Int) * 104817550116120612601418995723238405966368913940340951477632400230563325238520926114338723325186635070713655553479097831958517737 * 4258580558976903656059608628593064093624014092869849734417677372601540779117316849274556462002610729104548229538256125585968658374483556396540362752 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) = N3.frac (-26293094161029554408269296014644461208980988798804374751041121284679851913150336792630194724855746707499925386502393639276741335948499757361616232785) (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819434507496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26293094161029554408269296014644461208980988798804374751041121284679851913150336792630194724855746707499925386502393639276741335948499757361616232785 : Int) * 819434507496 + (1 : Int) * 89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792) * (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) = (-26293094160920417935591579885307593313265965084662138202860563010331741844180578649222568354656300120021605636023605324614244001595082463468512977233 : Int) * 89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 * 819434507496 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) + ((q11EdgeS000G007082F04LogUp - q11EdgeS000G007082F04LogDown) / q11EdgeS000G007082F04LogDown)) = N3.frac (-26293094160920417935591579885307593313265965084662138202860563010331741844180578649222568354656300120021605636023605324614244001595082463468512977233) (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26293094160920417935591579885307593313265965084662138202860563010331741844180578649222568354656300120021605636023605324614244001595082463468512977233 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792) * (42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 : Int) = (164812382412911129768331908209474598391300063258768893893996394092349213974368391392062566501345500400000244859658743834903796202558594603657627692882824145137176443 : Int) * 89430191738514976777251781200454345966104295950266844422771224824632356361463653834765685702054825311195512820303378637305341825864154684327347617792 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) + ((q11EdgeS000G007082F04LogUp - q11EdgeS000G007082F04LogDown) / q11EdgeS000G007082F04LogDown)) + ((q11EdgeS000G007082F04LogK : Rat) * L2.hi)) = N3.frac (164812382412911129768331908209474598391300063258768893893996394092349213974368391392062566501345500400000244859658743834903796202558594603657627692882824145137176443) (42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249476294585 : Int) * 42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 ≤ (164812382410481927482510274882017147360343831017040867894550120800878198212049898853504051370313554798908414137834704435269421507349290651992966750205714937933328517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25285432958236847107254679019774902214581943099045748599117678632166620333908550140989719579748744510915525246290538940538632458521716077974254264912847088430088192 rfl
  have hInt115 : (164812382410481927482510274882017147360343831017040867894550120800878198212049898853504051370313554798908414137834704435269421507349290651992966750205714937933328517 : Int) * 1099511627776 < ((4249476294585 : Int)+1) * 42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17358205527917221256531914036166844480986282737835337951962655470765525910838446659798056271527093058891295060632077368296083301644525894151441735087152911569911807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) + ((q11EdgeS000G007082F04LogK : Rat) * L2.lo))) = N3.frac (4249476294585) 1099511627776 := root129_rdn_cert (4249476294585 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249476294649 : Int)-1) * 42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 < (164812382412911129768331908209474598391300063258768893893996394092349213974368391392062566501345500400000244859658743834903796202558594603657627692882824145137176443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9672367811454605656452534921941138308059093105958517243306468498400661731831168037820279462132537421680454049714811857437196482809049812094377851732545655451680767 rfl
  have hInt119 : (164812382412911129768331908209474598391300063258768893893996394092349213974368391392062566501345500400000244859658743834903796202558594603657627692882824145137176443 : Int) * 1099511627776 ≤ (4249476294649 : Int) * 42643638486154068363786593055941746695568225836881086551080334102932146244746996800787775851275837569806820306922616308834715760166241972125696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32971270674699462707334058134000608387509132730922569307773865604531484512915828762967496389143300148126366257207804451397519277357192160031318148267454344548319232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) + ((q11EdgeS000G007082F04LogUp - q11EdgeS000G007082F04LogDown) / q11EdgeS000G007082F04LogDown)) + ((q11EdgeS000G007082F04LogK : Rat) * L2.hi))) = N3.frac (4249476294649) 1099511627776 := root129_rup_cert (4249476294649 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082F04LogPositive.lo = N3.frac (4249476294585) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G007082F04LogPositive.hi = N3.frac (4249476294649) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249476294585 : Int) * 1099511627776 = (4249476294585 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) + ((q11EdgeS000G007082F04LogK : Rat) * L2.lo))) = q11EdgeS000G007082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249476294649 : Int) * 1099511627776 = (4249476294649 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082F04LogY * q11EdgeS000G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F04LogY) * q11EdgeS000G007082F04LogP6) / ((1 : Rat) - (q11EdgeS000G007082F04LogY ^ 2))))) + ((q11EdgeS000G007082F04LogUp - q11EdgeS000G007082F04LogDown) / q11EdgeS000G007082F04LogDown)) + ((q11EdgeS000G007082F04LogK : Rat) * L2.hi))) = q11EdgeS000G007082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082F04LogValue : QI := ⟨((4249476294585 : Rat) / 1099511627776), ((4249476294649 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082F04LogValue_exact : logI q11EdgeS000G007082F04LogArgument = q11EdgeS000G007082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082F04LogArgument q11EdgeS000G007082F04LogK q11EdgeS000G007082F04LogPositive q11EdgeS000G007082F04LogValue q11EdgeS000G007082F04LogK_exact q11EdgeS000G007082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F04LogArgument = N3.frac (1192513068175714205016992445273082518230875561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (1192513068175714205016992445273082518230875561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192513068175714205016992445273082518230875560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F04LogPositive.lo = N3.frac (4249476294585) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G007082F04LogPositive.hi = N3.frac (4249476294649) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082F04LogValue.lo = N3.frac (4249476294585) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G007082F04LogValue.hi = N3.frac (4249476294649) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249476294585 : Int) * 1099511627776 = (4249476294585 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G007082F04LogPositive.lo = q11EdgeS000G007082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249476294649 : Int) * 1099511627776 = (4249476294649 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082F04LogPositive.hi = q11EdgeS000G007082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082F04AtanMagnitude : Rat := ((34532719699480182806669 : Rat) / 65866021950000000000)
def q11EdgeS000G007082F04AtanReduced : Rat := ((65866021950000000000 : Rat) / 34532719699480182806669)
def q11EdgeS000G007082F04AtanRatio : Rat := ((65866021950000000000 : Rat) / 34532719699480182806669)
def q11EdgeS000G007082F04AtanDown : Rat := ((2097154745 : Rat) / 1099511627776)
def q11EdgeS000G007082F04AtanUp : Rat := ((1048577373 : Rat) / 549755813888)
def q11EdgeS000G007082F04AtanIndex : Nat := 0
theorem q11EdgeS000G007082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082F04AtanArgument = q11EdgeS000G007082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082F04AtanArgument = N3.frac (34532719699480182806669) (65866021950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (0 : Int) * 65866021950000000000 ≤ (34532719699480182806669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532719699480182806669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082F04AtanMagnitude = N3.frac (34532719699480182806669) (65866021950000000000) := rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34532719699480182806669 : Int) * 65866021950000000000 = (34532719699480182806669 : Int) * 65866021950000000000 := rfl
  have hBridge11 : q11EdgeS000G007082F04AtanArgument = q11EdgeS000G007082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082F04AtanMagnitude = q11EdgeS000G007082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G007082F04AtanMagnitude = N3.frac (34532719699480182806669) (65866021950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (1 : Int) * 65866021950000000000 < (34532719699480182806669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34466853677530182806668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65866021950000000000 * (34532719699480182806669 : Int) = (65866021950000000000 : Int) * 1 * (34532719699480182806669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082F04AtanMagnitude) = N3.frac (65866021950000000000) (34532719699480182806669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082F04AtanReduced = N3.frac (65866021950000000000) (34532719699480182806669) := rfl
  have hInt14 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65866021950000000000 : Int) * 34532719699480182806669 = (65866021950000000000 : Int) * 34532719699480182806669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082F04AtanMagnitude) = q11EdgeS000G007082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082F04AtanIndex_exact : atIdx q11EdgeS000G007082F04AtanReduced = q11EdgeS000G007082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G007082F04AtanReduced = N3.frac (65866021950000000000) (34532719699480182806669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34532719699480182806669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34532719699480182806668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65866021950000000000 : Int) * 8 < (1 : Int) * 34532719699480182806669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34005791523880182806668 rfl
  have hBridge13 : q11EdgeS000G007082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082F04AtanIndex]
theorem q11EdgeS000G007082F04AtanRatio_exact : (q11EdgeS000G007082F04AtanReduced - (q11EdgeS000G007082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082F04AtanReduced * ((q11EdgeS000G007082F04AtanIndex : Rat) / 4)) = q11EdgeS000G007082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G007082F04AtanReduced = N3.frac (65866021950000000000) (34532719699480182806669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65866021950000000000 : Int) * 1 - (0 : Int) * 34532719699480182806669) * (34532719699480182806669 : Int) = (65866021950000000000 : Int) * 34532719699480182806669 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082F04AtanReduced - ((q11EdgeS000G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (65866021950000000000) (34532719699480182806669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65866021950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34532719699480182806669 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082F04AtanReduced * ((q11EdgeS000G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082F04AtanReduced * ((q11EdgeS000G007082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65866021950000000000 : Int) * 1 * (34532719699480182806669 : Int) = (65866021950000000000 : Int) * 34532719699480182806669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F04AtanReduced - ((q11EdgeS000G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F04AtanReduced * ((q11EdgeS000G007082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65866021950000000000) (34532719699480182806669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082F04AtanRatio = N3.frac (65866021950000000000) (34532719699480182806669) := rfl
  have hInt35 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34532719699480182806669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65866021950000000000 : Int) * 34532719699480182806669 = (65866021950000000000 : Int) * 34532719699480182806669 := rfl
  have hBridge38 : ((q11EdgeS000G007082F04AtanReduced - ((q11EdgeS000G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F04AtanReduced * ((q11EdgeS000G007082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082F04AtanDown_exact : rdn q11EdgeS000G007082F04AtanRatio = q11EdgeS000G007082F04AtanDown := by
  have hBridge1 : q11EdgeS000G007082F04AtanRatio = N3.frac (65866021950000000000) (34532719699480182806669) := rfl
  have hInt2 : 0 < (34532719699480182806669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2097154745 : Int) * 34532719699480182806669 ≤ (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33854406276726689005595 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 < ((2097154745 : Int)+1) * 34532719699480182806669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678313422753493801073 rfl
  have hBridge5 : (rdn q11EdgeS000G007082F04AtanRatio) = N3.frac (2097154745) 1099511627776 := root129_rdn_cert (2097154745 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2097154745 : Int) * 1099511627776 = (2097154745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082F04AtanRatio) = q11EdgeS000G007082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082F04AtanUp_exact : rup q11EdgeS000G007082F04AtanRatio = q11EdgeS000G007082F04AtanUp := by
  have hBridge1 : q11EdgeS000G007082F04AtanRatio = N3.frac (65866021950000000000) (34532719699480182806669) := rfl
  have hInt2 : 0 < (34532719699480182806669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2097154746 : Int)-1) * 34532719699480182806669 < (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33854406276726689005594 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 ≤ (2097154746 : Int) * 34532719699480182806669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 678313422753493801074 rfl
  have hBridge5 : (rup q11EdgeS000G007082F04AtanRatio) = N3.frac (2097154746) 1099511627776 := root129_rup_cert (2097154746 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F04AtanUp = N3.frac (1048577373) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2097154746 : Int) * 549755813888 = (1048577373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082F04AtanRatio) = q11EdgeS000G007082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082F04AtanH0 : Rat := ((255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS000G007082F04AtanH1 : Rat := ((70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513 : Rat) / (99 * 2 ^ 320))
def q11EdgeS000G007082F04AtanH2 : Rat := ((174917404879252329437104302920445686039576053278499218294830037897550525699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G007082F04AtanH3 : Rat := ((144688252693683542176551387825568765052733249375199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G007082F04AtanH4 : Rat := ((13298144433238700637632711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G007082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F04AtanP1 : Rat := ((4398058024476015025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082F04AtanP2 : Rat := ((19342914386657867976718211504025750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082F04AtanP3 : Rat := ((85071259834993192673075979983593779705948370284403140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082F04AtanP4 : Rat := ((374148336969575924898335603013612090631024483095613900806221043094687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082F04AtanP5 : Rat := ((1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082F04AtanP6 : Rat := ((7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082F04AtanH6_exact : hsum (-q11EdgeS000G007082F04AtanDown ^ 2) 6 0 = q11EdgeS000G007082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge8 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (-4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082F04AtanH5_exact : hsum (-q11EdgeS000G007082F04AtanDown ^ 2) 5 1 = q11EdgeS000G007082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge8 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (-4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4398058024476015025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH6)) = q11EdgeS000G007082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F04AtanDown ^ 2) 5 0 q11EdgeS000G007082F04AtanH6 q11EdgeS000G007082F04AtanH5 q11EdgeS000G007082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0f0ddcf9b23a5673 : q11EdgeS000G007082F04AtanH4 = N3.frac (13298144433238700637632711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanH4_exact : hsum (-q11EdgeS000G007082F04AtanDown ^ 2) 4 2 = q11EdgeS000G007082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge8 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (-4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F04AtanH4 = N3.frac (13298144433238700637632711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f0ddcf9b23a5673
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4398058024476015025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4398058024476015025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH5) = N3.frac (-4398058024476015025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4398058024476015025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298144433238700637632711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH5)) = N3.frac (13298144433238700637632711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298144433238700637632711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298144433238700637632711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH5)) = q11EdgeS000G007082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F04AtanDown ^ 2) 4 1 q11EdgeS000G007082F04AtanH5 q11EdgeS000G007082F04AtanH4 q11EdgeS000G007082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e34ce5daae6e24aa : q11EdgeS000G007082F04AtanH3 = N3.frac (144688252693683542176551387825568765052733249375199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanH3_exact : hsum (-q11EdgeS000G007082F04AtanDown ^ 2) 3 3 = q11EdgeS000G007082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge8 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (-4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F04AtanH3 = N3.frac (144688252693683542176551387825568765052733249375199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e34ce5daae6e24aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F04AtanH4 = N3.frac (13298144433238700637632711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f0ddcf9b23a5673
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4398058024476015025 : Int) * (13298144433238700637632711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-58486010835246516201516191893413314867482775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH4) = N3.frac (-58486010835246516201516191893413314867482775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-58486010835246516201516191893413314867482775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688252693683542176551387825568765052733249375199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH4)) = N3.frac (144688252693683542176551387825568765052733249375199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688252693683542176551387825568765052733249375199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688252693683542176551387825568765052733249375199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH4)) = q11EdgeS000G007082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F04AtanDown ^ 2) 3 2 q11EdgeS000G007082F04AtanH4 q11EdgeS000G007082F04AtanH3 q11EdgeS000G007082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3b701efd175b1350 : q11EdgeS000G007082F04AtanH2 = N3.frac (174917404879252329437104302920445686039576053278499218294830037897550525699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanH2_exact : hsum (-q11EdgeS000G007082F04AtanDown ^ 2) 2 4 = q11EdgeS000G007082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge8 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (-4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F04AtanH2 = N3.frac (174917404879252329437104302920445686039576053278499218294830037897550525699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b701efd175b1350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F04AtanH3 = N3.frac (144688252693683542176551387825568765052733249375199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e34ce5daae6e24aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4398058024476015025 : Int) * (144688252693683542176551387825568765052733249375199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-90906761543838328429930620649405468970502437411711841795206083766425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH3) = N3.frac (-90906761543838328429930620649405468970502437411711841795206083766425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-90906761543838328429930620649405468970502437411711841795206083766425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174917404879252329437104302920445686039576053278499218294830037897550525699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH3)) = N3.frac (174917404879252329437104302920445686039576053278499218294830037897550525699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174917404879252329437104302920445686039576053278499218294830037897550525699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174917404879252329437104302920445686039576053278499218294830037897550525699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH3)) = q11EdgeS000G007082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F04AtanDown ^ 2) 2 3 q11EdgeS000G007082F04AtanH3 q11EdgeS000G007082F04AtanH2 q11EdgeS000G007082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_18fd0e2dad43d053 : q11EdgeS000G007082F04AtanH1 = N3.frac (70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanH1_exact : hsum (-q11EdgeS000G007082F04AtanDown ^ 2) 1 5 = q11EdgeS000G007082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge8 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (-4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F04AtanH1 = N3.frac (70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18fd0e2dad43d053
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F04AtanH2 = N3.frac (174917404879252329437104302920445686039576053278499218294830037897550525699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b701efd175b1350
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4398058024476015025 : Int) * (174917404879252329437104302920445686039576053278499218294830037897550525699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-153859379229943154291616080472500844764965153786205187938014196650128031471291723941074525495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH2) = N3.frac (-153859379229943154291616080472500844764965153786205187938014196650128031471291723941074525495) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-153859379229943154291616080472500844764965153786205187938014196650128031471291723941074525495 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH2)) = N3.frac (70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH2)) = q11EdgeS000G007082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F04AtanDown ^ 2) 1 4 q11EdgeS000G007082F04AtanH2 q11EdgeS000G007082F04AtanH1 q11EdgeS000G007082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e98c00ab61c250fe : q11EdgeS000G007082F04AtanH0 = N3.frac (255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanH0_exact : hsum (-q11EdgeS000G007082F04AtanDown ^ 2) 0 6 = q11EdgeS000G007082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge8 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (-4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F04AtanH0 = N3.frac (255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e98c00ab61c250fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F04AtanH1 = N3.frac (70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18fd0e2dad43d053
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4398058024476015025 : Int) * (70487418326010802775881424687514747281044484272615755203064435043936600822729666859033807794381513 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-310007755793309529255788263953107192667392826770974597846798583462392756919741570051267198195498004859998022770232825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH1) = N3.frac (-310007755793309529255788263953107192667392826770974597846798583462392756919741570051267198195498004859998022770232825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-310007755793309529255788263953107192667392826770974597846798583462392756919741570051267198195498004859998022770232825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH1)) = N3.frac (255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F04AtanDown ^ 2)) * q11EdgeS000G007082F04AtanH1)) = q11EdgeS000G007082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F04AtanDown ^ 2) 0 5 q11EdgeS000G007082F04AtanH1 q11EdgeS000G007082F04AtanH0 q11EdgeS000G007082F04AtanH1_exact hBridge33
theorem q11EdgeS000G007082F04AtanP0_exact : (q11EdgeS000G007082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e75a8d7e584ae698 : q11EdgeS000G007082F04AtanP1 = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanP1_exact : (q11EdgeS000G007082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G007082F04AtanP1 = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e75a8d7e584ae698
  have hBridge2 : q11EdgeS000G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge10 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4398058024476015025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F04AtanP0 * (q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4398058024476015025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4398058024476015025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F04AtanP0 * (q11EdgeS000G007082F04AtanDown ^ 2)) = q11EdgeS000G007082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04AtanDown ^ 2) 0 q11EdgeS000G007082F04AtanP0 q11EdgeS000G007082F04AtanP1 q11EdgeS000G007082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8a176a6cb4c29550 : q11EdgeS000G007082F04AtanP2 = N3.frac (19342914386657867976718211504025750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanP2_exact : (q11EdgeS000G007082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G007082F04AtanP2 = N3.frac (19342914386657867976718211504025750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a176a6cb4c29550
  have hBridge2 : q11EdgeS000G007082F04AtanP1 = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e75a8d7e584ae698
  have hBridge3 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge10 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4398058024476015025 : Int) * (4398058024476015025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19342914386657867976718211504025750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F04AtanP1 * (q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (19342914386657867976718211504025750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19342914386657867976718211504025750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19342914386657867976718211504025750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F04AtanP1 * (q11EdgeS000G007082F04AtanDown ^ 2)) = q11EdgeS000G007082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04AtanDown ^ 2) 1 q11EdgeS000G007082F04AtanP1 q11EdgeS000G007082F04AtanP2 q11EdgeS000G007082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_14bfe238c27108bd : q11EdgeS000G007082F04AtanP3 = N3.frac (85071259834993192673075979983593779705948370284403140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanP3_exact : (q11EdgeS000G007082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G007082F04AtanP3 = N3.frac (85071259834993192673075979983593779705948370284403140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14bfe238c27108bd
  have hBridge2 : q11EdgeS000G007082F04AtanP2 = N3.frac (19342914386657867976718211504025750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a176a6cb4c29550
  have hBridge3 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge10 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19342914386657867976718211504025750625 : Int) * (4398058024476015025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (85071259834993192673075979983593779705948370284403140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F04AtanP2 * (q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (85071259834993192673075979983593779705948370284403140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85071259834993192673075979983593779705948370284403140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (85071259834993192673075979983593779705948370284403140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F04AtanP2 * (q11EdgeS000G007082F04AtanDown ^ 2)) = q11EdgeS000G007082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04AtanDown ^ 2) 2 q11EdgeS000G007082F04AtanP2 q11EdgeS000G007082F04AtanP3 q11EdgeS000G007082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e565f7b86776102 : q11EdgeS000G007082F04AtanP4 = N3.frac (374148336969575924898335603013612090631024483095613900806221043094687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanP4_exact : (q11EdgeS000G007082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G007082F04AtanP4 = N3.frac (374148336969575924898335603013612090631024483095613900806221043094687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e565f7b86776102
  have hBridge2 : q11EdgeS000G007082F04AtanP3 = N3.frac (85071259834993192673075979983593779705948370284403140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14bfe238c27108bd
  have hBridge3 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge10 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85071259834993192673075979983593779705948370284403140625 : Int) * (4398058024476015025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (374148336969575924898335603013612090631024483095613900806221043094687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F04AtanP3 * (q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (374148336969575924898335603013612090631024483095613900806221043094687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374148336969575924898335603013612090631024483095613900806221043094687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (374148336969575924898335603013612090631024483095613900806221043094687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F04AtanP3 * (q11EdgeS000G007082F04AtanDown ^ 2)) = q11EdgeS000G007082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04AtanDown ^ 2) 3 q11EdgeS000G007082F04AtanP3 q11EdgeS000G007082F04AtanP4 q11EdgeS000G007082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_073350ed32ed66d8 : q11EdgeS000G007082F04AtanP5 = N3.frac (1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanP5_exact : (q11EdgeS000G007082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G007082F04AtanP5 = N3.frac (1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_073350ed32ed66d8
  have hBridge2 : q11EdgeS000G007082F04AtanP4 = N3.frac (374148336969575924898335603013612090631024483095613900806221043094687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e565f7b86776102
  have hBridge3 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge10 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374148336969575924898335603013612090631024483095613900806221043094687890625 : Int) * (4398058024476015025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F04AtanP4 * (q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F04AtanP4 * (q11EdgeS000G007082F04AtanDown ^ 2)) = q11EdgeS000G007082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04AtanDown ^ 2) 4 q11EdgeS000G007082F04AtanP4 q11EdgeS000G007082F04AtanP5 q11EdgeS000G007082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4cc18040062d0170 : q11EdgeS000G007082F04AtanP6 = N3.frac (7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanP6_exact : (q11EdgeS000G007082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G007082F04AtanP6 = N3.frac (7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4cc18040062d0170
  have hBridge2 : q11EdgeS000G007082F04AtanP5 = N3.frac (1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_073350ed32ed66d8
  have hBridge3 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2097154745 : Int) * (2097154745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4398058024476015025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F04AtanDown ^ 2) = (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanDown) := pow_two q11EdgeS000G007082F04AtanDown
  have hBridge10 : (q11EdgeS000G007082F04AtanDown ^ 2) = N3.frac (4398058024476015025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1645526095753399470352627391208774580950107085881146460743111256082862699123159558623056640625 : Int) * (4398058024476015025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F04AtanP5 * (q11EdgeS000G007082F04AtanDown ^ 2)) = N3.frac (7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F04AtanP5 * (q11EdgeS000G007082F04AtanDown ^ 2)) = q11EdgeS000G007082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F04AtanDown ^ 2) 5 q11EdgeS000G007082F04AtanP5 q11EdgeS000G007082F04AtanP6 q11EdgeS000G007082F04AtanP5_exact hBridge19
def q11EdgeS000G007082F04AtanSeries : QI := ⟨((8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Rat) / (1287 * 2 ^ 520)), ((8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS000G007082F04AtanShifted : QI := ⟨((8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Rat) / (1287 * 2 ^ 520)), ((8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS000G007082F04AtanPositive : QI := ⟨((660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901 : Rat) / (122737884521484375 * 2 ^ 520)), ((660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G007082F04AtanValue : QI := ⟨((1725011673975 : Rat) / 1099511627776), ((1725011673977 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_511884bb473e9ee4 : q11EdgeS000G007082F04AtanSeries.lo = N3.frac (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0f3777097d38c17 : q11EdgeS000G007082F04AtanSeries.hi = N3.frac (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanSeries_exact : atser q11EdgeS000G007082F04AtanRatio = q11EdgeS000G007082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082F04AtanRatio q11EdgeS000G007082F04AtanDown q11EdgeS000G007082F04AtanUp q11EdgeS000G007082F04AtanH0 q11EdgeS000G007082F04AtanP6 q11EdgeS000G007082F04AtanSeries
    q11EdgeS000G007082F04AtanDown_exact q11EdgeS000G007082F04AtanUp_exact q11EdgeS000G007082F04AtanH0_exact q11EdgeS000G007082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F04AtanDown = N3.frac (2097154745) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082F04AtanUp = N3.frac (1048577373) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G007082F04AtanH0 = N3.frac (255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e98c00ab61c250fe
  have hBridge7 : q11EdgeS000G007082F04AtanP6 = N3.frac (7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4cc18040062d0170
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2097154745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2097154745 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (2097154745 : Int) * (255642427922848157066406742240034222451448206097266356795637429498940652186910358526764838707535449814149554027279231611399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (536121730741721506506320179588679698576440137538620071682834030573306361207173685274056090994667635833453105367942500013799408938255 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanH0) = N3.frac (536121730741721506506320179588679698576440137538620071682834030573306361207173685274056090994667635833453105367942500013799408938255) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2097154745 : Int) * (7237119249912926011469929850102830791396785625089163050228832542079246725910974950829110925084208897363525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15177358975085733621788087809960290332109874151403529338866069501431904437269915565707411660671688213677135262877197265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanP6) = N3.frac (15177358975085733621788087809960290332109874151403529338866069501431904437269915565707411660671688213677135262877197265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15177358975085733621788087809960290332109874151403529338866069501431904437269915565707411660671688213677135262877197265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15177358975085733621788087809960290332109874151403529338866069501431904437269915565707411660671688213677135262877197265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanP6) / (13 : Rat)) = N3.frac (15177358975085733621788087809960290332109874151403529338866069501431904437269915565707411660671688213677135262877197265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((536121730741721506506320179588679698576440137538620071682834030573306361207173685274056090994667635833453105367942500013799408938255 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15177358975085733621788087809960290332109874151403529338866069501431904437269915565707411660671688213677135262877197265625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanH0) - ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanP6) / (13 : Rat))) = N3.frac (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((536121730741721506506320179588679698576440137538620071682834030573306361207173685274056090994667635833453105367942500013799408938255 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15177358975085733621788087809960290332109874151403529338866069501431904437269915565707411660671688213677135262877197265625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (8425708235751939686201673323944788059454564175767848524208228386764790791365108093790827011913312755161874988691352835887578494269032024705361112593294414315 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanH0) + ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanP6) / (13 : Rat))) = N3.frac (8425708235751939686201673323944788059454564175767848524208228386764790791365108093790827011913312755161874988691352835887578494269032024705361112593294414315) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1048577373 : Int) * 1099511627776 - (2097154745 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082F04AtanUp - q11EdgeS000G007082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((8425708235751939686201673323944788059454564175767848524208228386764790791365108093790827011913312755161874988691352835887578494269032024705361112593294414315 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanH0) + ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F04AtanUp - q11EdgeS000G007082F04AtanDown)) = N3.frac (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082F04AtanSeries.lo = N3.frac (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_511884bb473e9ee4
  have hBridge52 : q11EdgeS000G007082F04AtanSeries.hi = N3.frac (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f3777097d38c17
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanH0) - ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanP6) / (13 : Rat))) = q11EdgeS000G007082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanH0) + ((q11EdgeS000G007082F04AtanDown * q11EdgeS000G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F04AtanUp - q11EdgeS000G007082F04AtanDown)) = q11EdgeS000G007082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c8cd98f97998f89 : q11EdgeS000G007082F04AtanShifted.lo = N3.frac (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f5d8f6d5c699e9f : q11EdgeS000G007082F04AtanShifted.hi = N3.frac (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanShifted_exact : atanS q11EdgeS000G007082F04AtanReduced = q11EdgeS000G007082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082F04AtanReduced q11EdgeS000G007082F04AtanRatio q11EdgeS000G007082F04AtanIndex q11EdgeS000G007082F04AtanSeries q11EdgeS000G007082F04AtanShifted
    q11EdgeS000G007082F04AtanIndex_exact q11EdgeS000G007082F04AtanRatio_exact q11EdgeS000G007082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F04AtanSeries.lo = N3.frac (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_511884bb473e9ee4
  have hBridge5 : q11EdgeS000G007082F04AtanSeries.hi = N3.frac (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f3777097d38c17
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082F04AtanSeries.lo) = N3.frac (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082F04AtanSeries.hi) = N3.frac (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082F04AtanShifted.lo = N3.frac (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c8cd98f97998f89
  have hBridge17 : q11EdgeS000G007082F04AtanShifted.hi = N3.frac (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f5d8f6d5c699e9f
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082F04AtanSeries.lo) = q11EdgeS000G007082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082F04AtanSeries.hi) = q11EdgeS000G007082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_751c6dd4aa3bc979 : q11EdgeS000G007082F04AtanPositive.lo = N3.frac (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18120173c632948c : q11EdgeS000G007082F04AtanPositive.hi = N3.frac (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F04AtanPositive_exact : atanP q11EdgeS000G007082F04AtanMagnitude = q11EdgeS000G007082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082F04AtanMagnitude q11EdgeS000G007082F04AtanReduced q11EdgeS000G007082F04AtanShifted q11EdgeS000G007082F04AtanPositive
    q11EdgeS000G007082F04AtanReduced_exact q11EdgeS000G007082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F04AtanMagnitude = N3.frac (34532719699480182806669) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (1 : Int) * 65866021950000000000 < (34532719699480182806669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34466853677530182806668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082F04AtanShifted.lo = N3.frac (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c8cd98f97998f89
  have hBridge24 : q11EdgeS000G007082F04AtanShifted.hi = N3.frac (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f5d8f6d5c699e9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (8425708239769630070458355325732903694198369211266294333818046257920525798402961521651865365008146709804589155574050096240828817935473569404605135782489870827 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F04AtanShifted.hi) = N3.frac (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (8425708235751939686201673323944785054337487108792591410166842014627305033610026115892017916431551471644796409248070825820069681274765716632579062908235820565 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F04AtanShifted.lo) = N3.frac (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082F04AtanPositive.lo = N3.frac (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_751c6dd4aa3bc979
  have hBridge46 : q11EdgeS000G007082F04AtanPositive.hi = N3.frac (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18120173c632948c
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F04AtanShifted.hi) = q11EdgeS000G007082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F04AtanShifted.lo) = q11EdgeS000G007082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082F04AtanValue_exact : atanI q11EdgeS000G007082F04AtanArgument = q11EdgeS000G007082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082F04AtanArgument q11EdgeS000G007082F04AtanMagnitude q11EdgeS000G007082F04AtanPositive q11EdgeS000G007082F04AtanValue
    q11EdgeS000G007082F04AtanMagnitude_exact q11EdgeS000G007082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F04AtanArgument = N3.frac (34532719699480182806669) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (0 : Int) * 65866021950000000000 ≤ (34532719699480182806669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532719699480182806669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F04AtanPositive.lo = N3.frac (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_751c6dd4aa3bc979
  have hBridge10 : q11EdgeS000G007082F04AtanPositive.hi = N3.frac (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18120173c632948c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1725011673975 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 402063065006563934797153166967284594722900530507471295162345549944443894958707796912171768520509565402710238515361938517760047857935066833696520640302736228587535535676850176 rfl
  have hInt13 : (660949975515719831292199579192366542528521473750034108630463084604272688859448224606103626290398422404375827719906824138844561139982220354916249052620191005224618726268624901 : Int) * 1099511627776 < ((1725011673975 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19222306229669523873544347014427416167381300818271143244154049129528524638573818301305092361834299622608877731855042621126213059520383252266860860449954971412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G007082F04AtanPositive.lo) = N3.frac (1725011673975) 1099511627776 := root129_rdn_cert (1725011673975 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1725011673977 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 402063067322604756227990979947514238737708711814897447319215859257092147745003948052242056123272129460825139474996035421324183492735233252120986120204319843696921888300204031 rfl
  have hInt17 : (660949975516102988107379801558056617010277221347110342074697514185104627213894599650515221886822387246777725950474204023665519279264713709094340680624583853404336451643482107 : Int) * 1099511627776 ≤ (1725011673977 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19222303913628702442706534034197772152573119510844991087283739816880271852277667161234804759071735564493976772220945717562077424720216833842395380548371356303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G007082F04AtanPositive.hi) = N3.frac (1725011673977) 1099511627776 := root129_rup_cert (1725011673977 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082F04AtanValue.lo = N3.frac (1725011673975) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082F04AtanValue.hi = N3.frac (1725011673977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725011673975 : Int) * 1099511627776 = (1725011673975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082F04AtanPositive.lo) = q11EdgeS000G007082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725011673977 : Int) * 1099511627776 = (1725011673977 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082F04AtanPositive.hi) = q11EdgeS000G007082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082F04 : EV := ⟨⟨((7103260881653 : Rat) / 1099511627776), ((7103260881875 : Rat) / 1099511627776)⟩, ⟨((4249476294585 : Rat) / 2199023255552), ((4249476294649 : Rat) / 2199023255552)⟩, ⟨((1725011673975 : Rat) / 1099511627776), ((1725011673977 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082F04AtU_exact : edge q11EdgeS000G007082F04U q11EdgeS000G007082Y = q11EdgeS000G007082F04 := by
  refine q11Edge082_exact q11EdgeS000G007082F04U q11EdgeS000G007082Y q11EdgeS000G007082F04LogArgument q11EdgeS000G007082F04AtanArgument q11EdgeS000G007082F04LogValue q11EdgeS000G007082F04AtanValue q11EdgeS000G007082F04
    q11EdgeS000G007082F04LogArgument_exact q11EdgeS000G007082F04AtanArgument_exact q11EdgeS000G007082F04LogValue_exact q11EdgeS000G007082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F04U = N3.frac (34532719699480182806669) (5000165455763525405000) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (5000165455763525405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000165455763525404999 rfl
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (34532719699480182806669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532719699480182806669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082F04LogValue.lo = N3.frac (4249476294585) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G007082F04LogValue.hi = N3.frac (4249476294649) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249476294585 : Int) * (2199023255552 : Int) = (4249476294585 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.lo) = N3.frac (4249476294585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249476294649 : Int) * (2199023255552 : Int) = (4249476294649 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.hi) = N3.frac (4249476294649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082F04AtanValue.lo = N3.frac (1725011673975) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082F04AtanValue.hi = N3.frac (1725011673977) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249476294585 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050453039033 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050453039033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34532719699480182806669 : Int) * (2050453039033 : Int) * (10995480118831757477959759298560000 : Int) = (70807720053873887306292846549711077 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.lo) - (1 : Rat))) = N3.frac (70807720053873887306292846549711077) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1725011673975 : Int) * (8590218842837310529656061952 : Int) = (177530713721943115236328125 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082F04AtanValue.lo) = N3.frac (177530713721943115236328125) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70807720053873887306292846549711077 : Int) * 8590218842837310529656061952 + (177530713721943115236328125 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (71034959367437974493795346549711077 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F04AtanValue.lo)) = N3.frac (71034959367437974493795346549711077) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249476294649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050453039097 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050453039097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34532719699480182806669 : Int) * (2050453039097 : Int) * (10995480118831757477959759298560000 : Int) = (70807720056083981367059578249337893 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.hi) - (1 : Rat))) = N3.frac (70807720056083981367059578249337893) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1725011673977 : Int) * (8590218842837310529656061952 : Int) = (177530713722148946554921875 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082F04AtanValue.hi) = N3.frac (177530713722148946554921875) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70807720056083981367059578249337893 : Int) * 8590218842837310529656061952 + (177530713722148946554921875 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (71034959369648332018649878249337893 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F04AtanValue.hi)) = N3.frac (71034959369648332018649878249337893) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7103260881653 : Int) * 10995480118831757477959759298560000 ≤ (71034959367437974493795346549711077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2843795121375546341881121448394752 rfl
  have hInt80 : (71034959367437974493795346549711077 : Int) * 1099511627776 < ((7103260881653 : Int)+1) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8151684997456211136078637850165247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F04AtanValue.lo))) = N3.frac (7103260881653) 1099511627776 := root129_rdn_cert (7103260881653 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7103260881875 : Int)-1) * 10995480118831757477959759298560000 < (71034959369648332018649878249337893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3156488979293670379646668366675967 rfl
  have hInt84 : (71034959369648332018649878249337893 : Int) * 1099511627776 ≤ (7103260881875 : Int) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7838991139538087098313090931884032 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F04AtanValue.hi))) = N3.frac (7103260881875) 1099511627776 := root129_rup_cert (7103260881875 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082F04.g.lo = N3.frac (7103260881653) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7103260881653 : Int) * 1099511627776 = (7103260881653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F04AtanValue.lo))) = q11EdgeS000G007082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082F04.g.hi = N3.frac (7103260881875) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7103260881875 : Int) * 1099511627776 = (7103260881875 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F04AtanValue.hi))) = q11EdgeS000G007082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082F04.l.lo = N3.frac (4249476294585) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249476294585 : Int) * 2199023255552 = (4249476294585 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.lo) = q11EdgeS000G007082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082F04.l.hi = N3.frac (4249476294649) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249476294649 : Int) * 2199023255552 = (4249476294649 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F04LogValue.hi) = q11EdgeS000G007082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082F04.a.lo = N3.frac (1725011673975) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725011673975 : Int) * 1099511627776 = (1725011673975 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082F04AtanValue.lo = q11EdgeS000G007082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082F04.a.hi = N3.frac (1725011673977) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725011673977 : Int) * 1099511627776 = (1725011673977 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082F04AtanValue.hi = q11EdgeS000G007082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082F04_exact : edge (q11EdgeS000G007082X + frequencyEdge 4) q11EdgeS000G007082Y = q11EdgeS000G007082F04 := by
  rw [q11EdgeS000G007082F04U_exact]
  exact q11EdgeS000G007082F04AtU_exact

end Li2Lean.P0.Q11Data
end
