/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082P07U : Rat := ((799903565159001697307 : Rat) / 625761790182715105625)
def q11EdgeS001G005082P07LogArgument : Rat := ((642342528489816452439161001156506851052249 : Rat) / 391577818052676363145262947323554906640625)
def q11EdgeS001G005082P07AtanArgument : Rat := ((799903565159001697307 : Rat) / 49968139206250000000)
theorem q11EdgeS001G005082P07U_exact : q11EdgeS001G005082X - pinnedEdge 7 = q11EdgeS001G005082P07U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625761790182715105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (36 : Int) * 5006094321461720845000) * (625761790182715105625 : Int) = (799903565159001697307 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 7) = N3.frac (799903565159001697307) (625761790182715105625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P07U = N3.frac (799903565159001697307) (625761790182715105625) := rfl
  have hInt9 : (625761790182715105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625761790182715105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799903565159001697307 : Int) * 625761790182715105625 = (799903565159001697307 : Int) * 625761790182715105625 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 7) = q11EdgeS001G005082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P07LogArgument_exact : q11EdgeS001G005082P07U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P07LogArgument := by
  have hBridge1 : q11EdgeS001G005082P07U = N3.frac (799903565159001697307) (625761790182715105625) := rfl
  have hInt2 : (625761790182715105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625761790182715105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799903565159001697307 : Int) * (799903565159001697307 : Int) * (391577818052676363145262947323554906640625 : Int) = (639845713554081274059121938656506851052249 : Int) * 625761790182715105625 * 625761790182715105625 := rfl
  have hBridge6 : (q11EdgeS001G005082P07U * q11EdgeS001G005082P07U) = N3.frac (639845713554081274059121938656506851052249) (391577818052676363145262947323554906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07U ^ 2) = (q11EdgeS001G005082P07U * q11EdgeS001G005082P07U) := pow_two q11EdgeS001G005082P07U
  have hBridge8 : (q11EdgeS001G005082P07U ^ 2) = N3.frac (639845713554081274059121938656506851052249) (391577818052676363145262947323554906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((639845713554081274059121938656506851052249 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 391577818052676363145262947323554906640625) * (391577818052676363145262947323554906640625 : Int) = (642342528489816452439161001156506851052249 : Int) * 391577818052676363145262947323554906640625 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P07U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (642342528489816452439161001156506851052249) (391577818052676363145262947323554906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P07LogArgument = N3.frac (642342528489816452439161001156506851052249) (391577818052676363145262947323554906640625) := rfl
  have hInt23 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642342528489816452439161001156506851052249 : Int) * 391577818052676363145262947323554906640625 = (642342528489816452439161001156506851052249 : Int) * 391577818052676363145262947323554906640625 := rfl
  have hBridge26 : ((q11EdgeS001G005082P07U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P07AtanArgument_exact : q11EdgeS001G005082P07U / q11EdgeS001G005082Y = q11EdgeS001G005082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P07U = N3.frac (799903565159001697307) (625761790182715105625) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (625761790182715105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49968139206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799903565159001697307 : Int) * 1001218864292344169 * (49968139206250000000 : Int) = (799903565159001697307 : Int) * 625761790182715105625 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P07U / q11EdgeS001G005082Y) = N3.frac (799903565159001697307) (49968139206250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P07AtanArgument = N3.frac (799903565159001697307) (49968139206250000000) := rfl
  have hInt10 : (49968139206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49968139206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799903565159001697307 : Int) * 49968139206250000000 = (799903565159001697307 : Int) * 49968139206250000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P07U / q11EdgeS001G005082Y) = q11EdgeS001G005082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P07LogK : Int := 1
def q11EdgeS001G005082P07LogDown : Rat := ((901817016349 : Rat) / 1099511627776)
def q11EdgeS001G005082P07LogUp : Rat := ((450908508175 : Rat) / 549755813888)
def q11EdgeS001G005082P07LogY : Rat := ((-197694611427 : Rat) / 2001328644125)
theorem q11EdgeS001G005082P07LogK_exact : logRed q11EdgeS001G005082P07LogArgument = q11EdgeS001G005082P07LogK := by
  have hBridge1 : q11EdgeS001G005082P07LogArgument = N3.frac (642342528489816452439161001156506851052249) (391577818052676363145262947323554906640625) := rfl
  have hInt2 : (391577818052676363145262947323554906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-178132466703631885327092849644058983067876 : Int) * 642342528489816452439161001156506851052249 + (292207714005767571978773106728386321386901 : Int) * 391577818052676363145262947323554906640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P07LogArgument.num = (642342528489816452439161001156506851052249 : Int) ∧ q11EdgeS001G005082P07LogArgument.den = (391577818052676363145262947323554906640625 : Nat) := N3.canonical hInt2 (-178132466703631885327092849644058983067876) (292207714005767571978773106728386321386901) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642342528489816452439161001156506851052249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642342528489816452439161001156506851052249 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642342528489816452439161001156506851052249 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391577818052676363145262947323554906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391577818052676363145262947323554906640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391577818052676363145262947323554906640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642342528489816452439161001156506851052249 : Int) * 1 * (391577818052676363145262947323554906640625 : Int) = (642342528489816452439161001156506851052249 : Int) * 391577818052676363145262947323554906640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P07LogArgument / pow2z (0 : Int)) = N3.frac (642342528489816452439161001156506851052249) (391577818052676363145262947323554906640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391577818052676363145262947323554906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391577818052676363145262947323554906640624 rfl
  have hInt41 : (4 : Int) * 391577818052676363145262947323554906640625 < (642342528489816452439161001156506851052249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360716313258743904736431214175300926594246 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G005082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642342528489816452439161001156506851052249 : Int) - (Nat.log2 391577818052676363145262947323554906640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G005082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G005082P07LogDown_exact : rdn (q11EdgeS001G005082P07LogArgument / pow2z q11EdgeS001G005082P07LogK) = q11EdgeS001G005082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogArgument = N3.frac (642342528489816452439161001156506851052249) (391577818052676363145262947323554906640625) := rfl
  have hInt10 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783155636105352726290525894647109813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642342528489816452439161001156506851052249 : Int) * 1 * (783155636105352726290525894647109813281250 : Int) = (642342528489816452439161001156506851052249 : Int) * 391577818052676363145262947323554906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P07LogArgument / pow2z q11EdgeS001G005082P07LogK) = N3.frac (642342528489816452439161001156506851052249) (783155636105352726290525894647109813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783155636105352726290525894647109813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901817016349 : Int) * 783155636105352726290525894647109813281250 ≤ (642342528489816452439161001156506851052249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157368409292685132548184265098907830511974 rfl
  have hInt18 : (642342528489816452439161001156506851052249 : Int) * 1099511627776 < ((901817016349 : Int)+1) * 783155636105352726290525894647109813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625787226812667593742341629548201982769275 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P07LogArgument / pow2z q11EdgeS001G005082P07LogK)) = N3.frac (901817016349) 1099511627776 := root129_rdn_cert (901817016349 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P07LogDown = N3.frac (901817016349) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901817016349 : Int) * 1099511627776 = (901817016349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P07LogArgument / pow2z q11EdgeS001G005082P07LogK)) = q11EdgeS001G005082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P07LogUp_exact : rup (q11EdgeS001G005082P07LogArgument / pow2z q11EdgeS001G005082P07LogK) = q11EdgeS001G005082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogArgument = N3.frac (642342528489816452439161001156506851052249) (391577818052676363145262947323554906640625) := rfl
  have hInt10 : (391577818052676363145262947323554906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783155636105352726290525894647109813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642342528489816452439161001156506851052249 : Int) * 1 * (783155636105352726290525894647109813281250 : Int) = (642342528489816452439161001156506851052249 : Int) * 391577818052676363145262947323554906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P07LogArgument / pow2z q11EdgeS001G005082P07LogK) = N3.frac (642342528489816452439161001156506851052249) (783155636105352726290525894647109813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783155636105352726290525894647109813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901817016350 : Int)-1) * 783155636105352726290525894647109813281250 < (642342528489816452439161001156506851052249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157368409292685132548184265098907830511973 rfl
  have hInt18 : (642342528489816452439161001156506851052249 : Int) * 1099511627776 ≤ (901817016350 : Int) * 783155636105352726290525894647109813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 625787226812667593742341629548201982769276 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P07LogArgument / pow2z q11EdgeS001G005082P07LogK)) = N3.frac (901817016350) 1099511627776 := root129_rup_cert (901817016350 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P07LogUp = N3.frac (450908508175) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901817016350 : Int) * 549755813888 = (450908508175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P07LogArgument / pow2z q11EdgeS001G005082P07LogK)) = q11EdgeS001G005082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P07LogY_exact : logCoordinate q11EdgeS001G005082P07LogDown = q11EdgeS001G005082P07LogY := by
  have hBridge1 : q11EdgeS001G005082P07LogDown = N3.frac (901817016349) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901817016349 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197694611427 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P07LogDown - (1 : Rat)) = N3.frac (-197694611427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901817016349 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001328644125 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P07LogDown + (1 : Rat)) = N3.frac (2001328644125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197694611427 : Int) * 1099511627776 * (2001328644125 : Int) = (-197694611427 : Int) * 1099511627776 * (2001328644125 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P07LogDown - (1 : Rat)) / (q11EdgeS001G005082P07LogDown + (1 : Rat))) = N3.frac (-197694611427) (2001328644125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P07LogDown = ((q11EdgeS001G005082P07LogDown - (1 : Rat)) / (q11EdgeS001G005082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P07LogDown = N3.frac (-197694611427) (2001328644125) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt23 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197694611427 : Int) * 2001328644125 = (-197694611427 : Int) * 2001328644125 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P07LogDown = q11EdgeS001G005082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P07LogH0 : Rat := ((79633065834607811970889503701180663043582263404649708816720513769342711779536796112807634063241365867816133070686629359516668 : Rat) / 79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125)
def q11EdgeS001G005082P07LogH1 : Rat := ((19933842156430152640758288267011404555637498802084194985720090205334162880066126433744257182080146701 : Rat) / 59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375)
def q11EdgeS001G005082P07LogH2 : Rat := ((996484759643737002137579293231437312928728924043485159130280060899208455648 : Rat) / 4947675326309831403049454593375716336679599961510264408614912158966064453125)
def q11EdgeS001G005082P07LogH3 : Rat := ((177818131663989744496102211434353546782732326963687 : Rat) / 1235277042834586342540816194049925661113925048828125)
def q11EdgeS001G005082P07LogH4 : Rat := ((44410228194232772537958836 : Rat) / 396526317837725878804546875)
def q11EdgeS001G005082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P07LogP1 : Rat := ((39083159387272518976329 : Rat) / 4005316341795210897015625)
def q11EdgeS001G005082P07LogP2 : Rat := ((1527493347690948020944771040893105406062316241 : Rat) / 16042558997851770682348262260388644949531494140625)
def q11EdgeS001G005082P07LogP3 : Rat := ((59699265970803800843178795345974550870034334584575702559779991259289 : Rat) / 64255523718309498740902007706178134242592207292341096215778079986572265625)
def q11EdgeS001G005082P07LogP4 : Rat := ((2333235927240099419709318006452462652869295794725445908093456545974656059441281005892370081 : Rat) / 257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625)
def q11EdgeS001G005082P07LogP5 : Rat := ((91190231632435391704651001875310062570616692562664480495277198514567666627621189115643980918323320458625746812649 : Rat) / 1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625)
def q11EdgeS001G005082P07LogP6 : Rat := ((3564002357452772681548328423042560704831618895860610775931888482200949285262284610768544743472201976763019882311101006005669240028785521 : Rat) / 4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625)
theorem q11EdgeS001G005082P07LogH6_exact : hsum (q11EdgeS001G005082P07LogY ^ 2) 6 0 = q11EdgeS001G005082P07LogH6 := by
  have hBridge1 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt2 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge6 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge8 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P07LogH5_exact : hsum (q11EdgeS001G005082P07LogY ^ 2) 5 1 = q11EdgeS001G005082P07LogH5 := by
  have hBridge1 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt2 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge6 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge8 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39083159387272518976329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4005316341795210897015625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH6)) = q11EdgeS001G005082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 5 0 q11EdgeS001G005082P07LogH6 q11EdgeS001G005082P07LogH5 q11EdgeS001G005082P07LogH6_exact hBridge32
theorem q11EdgeS001G005082P07LogH4_exact : hsum (q11EdgeS001G005082P07LogY ^ 2) 4 2 = q11EdgeS001G005082P07LogH4 := by
  have hBridge1 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt2 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge6 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge8 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogH4 = N3.frac (44410228194232772537958836) (396526317837725878804546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44058479759747319867171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39083159387272518976329 : Int) * (1 : Int) * (44058479759747319867171875 : Int) = (39083159387272518976329 : Int) * 4005316341795210897015625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH5) = N3.frac (39083159387272518976329) (44058479759747319867171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44058479759747319867171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396526317837725878804546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44058479759747319867171875 + (39083159387272518976329 : Int) * 9) * (396526317837725878804546875 : Int) = (44410228194232772537958836 : Int) * 9 * 44058479759747319867171875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH5)) = N3.frac (44410228194232772537958836) (396526317837725878804546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396526317837725878804546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396526317837725878804546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44410228194232772537958836 : Int) * 396526317837725878804546875 = (44410228194232772537958836 : Int) * 396526317837725878804546875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH5)) = q11EdgeS001G005082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 4 1 q11EdgeS001G005082P07LogH5 q11EdgeS001G005082P07LogH4 q11EdgeS001G005082P07LogH5_exact hBridge32
theorem q11EdgeS001G005082P07LogH3_exact : hsum (q11EdgeS001G005082P07LogY ^ 2) 3 3 = q11EdgeS001G005082P07LogH3 := by
  have hBridge1 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt2 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge6 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge8 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogH3 = N3.frac (177818131663989744496102211434353546782732326963687) (1235277042834586342540816194049925661113925048828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P07LogH4 = N3.frac (44410228194232772537958836) (396526317837725878804546875) := rfl
  have hInt19 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396526317837725878804546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176468148976369477505830884864275094444846435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39083159387272518976329 : Int) * (44410228194232772537958836 : Int) * (176468148976369477505830884864275094444846435546875 : Int) = (192854669660038141467332367154064619697984488116 : Int) * 4005316341795210897015625 * 396526317837725878804546875 := rfl
  have hBridge23 : ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH4) = N3.frac (192854669660038141467332367154064619697984488116) (176468148976369477505830884864275094444846435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176468148976369477505830884864275094444846435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1235277042834586342540816194049925661113925048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176468148976369477505830884864275094444846435546875 + (192854669660038141467332367154064619697984488116 : Int) * 7) * (1235277042834586342540816194049925661113925048828125 : Int) = (177818131663989744496102211434353546782732326963687 : Int) * 7 * 176468148976369477505830884864275094444846435546875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH4)) = N3.frac (177818131663989744496102211434353546782732326963687) (1235277042834586342540816194049925661113925048828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1235277042834586342540816194049925661113925048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1235277042834586342540816194049925661113925048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177818131663989744496102211434353546782732326963687 : Int) * 1235277042834586342540816194049925661113925048828125 = (177818131663989744496102211434353546782732326963687 : Int) * 1235277042834586342540816194049925661113925048828125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH4)) = q11EdgeS001G005082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 3 2 q11EdgeS001G005082P07LogH4 q11EdgeS001G005082P07LogH3 q11EdgeS001G005082P07LogH4_exact hBridge32
theorem q11EdgeS001G005082P07LogH2_exact : hsum (q11EdgeS001G005082P07LogY ^ 2) 2 4 = q11EdgeS001G005082P07LogH2 := by
  have hBridge1 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt2 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge6 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge8 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogH2 = N3.frac (996484759643737002137579293231437312928728924043485159130280060899208455648) (4947675326309831403049454593375716336679599961510264408614912158966064453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P07LogH3 = N3.frac (177818131663989744496102211434353546782732326963687) (1235277042834586342540816194049925661113925048828125) := rfl
  have hInt19 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1235277042834586342540816194049925661113925048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4947675326309831403049454593375716336679599961510264408614912158966064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39083159387272518976329 : Int) * (177818131663989744496102211434353546782732326963687 : Int) * (4947675326309831403049454593375716336679599961510264408614912158966064453125 : Int) = (6949694381770721527688374556294045592808931741432277407297629105995565023 : Int) * 4005316341795210897015625 * 1235277042834586342540816194049925661113925048828125 := rfl
  have hBridge23 : ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH3) = N3.frac (6949694381770721527688374556294045592808931741432277407297629105995565023) (4947675326309831403049454593375716336679599961510264408614912158966064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4947675326309831403049454593375716336679599961510264408614912158966064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4947675326309831403049454593375716336679599961510264408614912158966064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4947675326309831403049454593375716336679599961510264408614912158966064453125 + (6949694381770721527688374556294045592808931741432277407297629105995565023 : Int) * 5) * (4947675326309831403049454593375716336679599961510264408614912158966064453125 : Int) = (996484759643737002137579293231437312928728924043485159130280060899208455648 : Int) * 5 * 4947675326309831403049454593375716336679599961510264408614912158966064453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH3)) = N3.frac (996484759643737002137579293231437312928728924043485159130280060899208455648) (4947675326309831403049454593375716336679599961510264408614912158966064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4947675326309831403049454593375716336679599961510264408614912158966064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4947675326309831403049454593375716336679599961510264408614912158966064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (996484759643737002137579293231437312928728924043485159130280060899208455648 : Int) * 4947675326309831403049454593375716336679599961510264408614912158966064453125 = (996484759643737002137579293231437312928728924043485159130280060899208455648 : Int) * 4947675326309831403049454593375716336679599961510264408614912158966064453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH3)) = q11EdgeS001G005082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 2 3 q11EdgeS001G005082P07LogH3 q11EdgeS001G005082P07LogH2 q11EdgeS001G005082P07LogH3_exact hBridge32
theorem q11EdgeS001G005082P07LogH1_exact : hsum (q11EdgeS001G005082P07LogY ^ 2) 1 5 = q11EdgeS001G005082P07LogH1 := by
  have hBridge1 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt2 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge6 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge8 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogH1 = N3.frac (19933842156430152640758288267011404555637498802084194985720090205334162880066126433744257182080146701) (59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P07LogH2 = N3.frac (996484759643737002137579293231437312928728924043485159130280060899208455648) (4947675326309831403049454593375716336679599961510264408614912158966064453125) := rfl
  have hInt19 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4947675326309831403049454593375716336679599961510264408614912158966064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19817004838365720281965853870896583434115180781310067329810370431066804325453009724438190460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39083159387272518976329 : Int) * (996484759643737002137579293231437312928728924043485159130280060899208455648 : Int) * (19817004838365720281965853870896583434115180781310067329810370431066804325453009724438190460205078125 : Int) = (38945772688144119597478132038273707174106006924709218636573258089119518204372236435355573958356192 : Int) * 4005316341795210897015625 * 4947675326309831403049454593375716336679599961510264408614912158966064453125 := rfl
  have hBridge23 : ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH2) = N3.frac (38945772688144119597478132038273707174106006924709218636573258089119518204372236435355573958356192) (19817004838365720281965853870896583434115180781310067329810370431066804325453009724438190460205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19817004838365720281965853870896583434115180781310067329810370431066804325453009724438190460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19817004838365720281965853870896583434115180781310067329810370431066804325453009724438190460205078125 + (38945772688144119597478132038273707174106006924709218636573258089119518204372236435355573958356192 : Int) * 3) * (59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375 : Int) = (19933842156430152640758288267011404555637498802084194985720090205334162880066126433744257182080146701 : Int) * 3 * 19817004838365720281965853870896583434115180781310067329810370431066804325453009724438190460205078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH2)) = N3.frac (19933842156430152640758288267011404555637498802084194985720090205334162880066126433744257182080146701) (59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19933842156430152640758288267011404555637498802084194985720090205334162880066126433744257182080146701 : Int) * 59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375 = (19933842156430152640758288267011404555637498802084194985720090205334162880066126433744257182080146701 : Int) * 59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH2)) = q11EdgeS001G005082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 1 4 q11EdgeS001G005082P07LogH2 q11EdgeS001G005082P07LogH1 q11EdgeS001G005082P07LogH2_exact hBridge32
theorem q11EdgeS001G005082P07LogH0_exact : hsum (q11EdgeS001G005082P07LogY ^ 2) 0 6 = q11EdgeS001G005082P07LogH0 := by
  have hBridge1 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt2 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge6 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge8 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P07LogH0 = N3.frac (79633065834607811970889503701180663043582263404649708816720513769342711779536796112807634063241365867816133070686629359516668) (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P07LogH1 = N3.frac (19933842156430152640758288267011404555637498802084194985720090205334162880066126433744257182080146701) (59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375) := rfl
  have hInt19 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39083159387272518976329 : Int) * (19933842156430152640758288267011404555637498802084194985720090205334162880066126433744257182080146701 : Int) * (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 : Int) = (259692510066830597616756447987849134398522171488516326240011474350757039731176863331056156606236708711122740009596888813543 : Int) * 4005316341795210897015625 * 59451014515097160845897561612689750302345542343930201989431111293200412976359029173314571380615234375 := rfl
  have hBridge23 : ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH1) = N3.frac (259692510066830597616756447987849134398522171488516326240011474350757039731176863331056156606236708711122740009596888813543) (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 + (259692510066830597616756447987849134398522171488516326240011474350757039731176863331056156606236708711122740009596888813543 : Int) * 1) * (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 : Int) = (79633065834607811970889503701180663043582263404649708816720513769342711779536796112807634063241365867816133070686629359516668 : Int) * 1 * 79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH1)) = N3.frac (79633065834607811970889503701180663043582263404649708816720513769342711779536796112807634063241365867816133070686629359516668) (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79633065834607811970889503701180663043582263404649708816720513769342711779536796112807634063241365867816133070686629359516668 : Int) * 79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 = (79633065834607811970889503701180663043582263404649708816720513769342711779536796112807634063241365867816133070686629359516668 : Int) * 79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P07LogY ^ 2) * q11EdgeS001G005082P07LogH1)) = q11EdgeS001G005082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 0 5 q11EdgeS001G005082P07LogH1 q11EdgeS001G005082P07LogH0 q11EdgeS001G005082P07LogH1_exact hBridge32
theorem q11EdgeS001G005082P07LogP0_exact : (q11EdgeS001G005082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P07LogP0 := by
  have hBridge1 : q11EdgeS001G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P07LogP1_exact : (q11EdgeS001G005082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P07LogP1 := by
  have hBridge1 : q11EdgeS001G005082P07LogP1 = N3.frac (39083159387272518976329) (4005316341795210897015625) := rfl
  have hBridge2 : q11EdgeS001G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt4 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge8 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge10 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39083159387272518976329 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 1 * 4005316341795210897015625 := rfl
  have hBridge15 : (q11EdgeS001G005082P07LogP0 * (q11EdgeS001G005082P07LogY ^ 2)) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39083159387272518976329 : Int) * 4005316341795210897015625 = (39083159387272518976329 : Int) * 4005316341795210897015625 := rfl
  have hBridge19 : (q11EdgeS001G005082P07LogP0 * (q11EdgeS001G005082P07LogY ^ 2)) = q11EdgeS001G005082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 0 q11EdgeS001G005082P07LogP0 q11EdgeS001G005082P07LogP1 q11EdgeS001G005082P07LogP0_exact hBridge19
theorem q11EdgeS001G005082P07LogP2_exact : (q11EdgeS001G005082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P07LogP2 := by
  have hBridge1 : q11EdgeS001G005082P07LogP2 = N3.frac (1527493347690948020944771040893105406062316241) (16042558997851770682348262260388644949531494140625) := rfl
  have hBridge2 : q11EdgeS001G005082P07LogP1 = N3.frac (39083159387272518976329) (4005316341795210897015625) := rfl
  have hBridge3 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt4 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge8 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge10 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge9.trans hBridge8
  have hInt11 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16042558997851770682348262260388644949531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39083159387272518976329 : Int) * (39083159387272518976329 : Int) * (16042558997851770682348262260388644949531494140625 : Int) = (1527493347690948020944771040893105406062316241 : Int) * 4005316341795210897015625 * 4005316341795210897015625 := rfl
  have hBridge15 : (q11EdgeS001G005082P07LogP1 * (q11EdgeS001G005082P07LogY ^ 2)) = N3.frac (1527493347690948020944771040893105406062316241) (16042558997851770682348262260388644949531494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16042558997851770682348262260388644949531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16042558997851770682348262260388644949531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1527493347690948020944771040893105406062316241 : Int) * 16042558997851770682348262260388644949531494140625 = (1527493347690948020944771040893105406062316241 : Int) * 16042558997851770682348262260388644949531494140625 := rfl
  have hBridge19 : (q11EdgeS001G005082P07LogP1 * (q11EdgeS001G005082P07LogY ^ 2)) = q11EdgeS001G005082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 1 q11EdgeS001G005082P07LogP1 q11EdgeS001G005082P07LogP2 q11EdgeS001G005082P07LogP1_exact hBridge19
theorem q11EdgeS001G005082P07LogP3_exact : (q11EdgeS001G005082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P07LogP3 := by
  have hBridge1 : q11EdgeS001G005082P07LogP3 = N3.frac (59699265970803800843178795345974550870034334584575702559779991259289) (64255523718309498740902007706178134242592207292341096215778079986572265625) := rfl
  have hBridge2 : q11EdgeS001G005082P07LogP2 = N3.frac (1527493347690948020944771040893105406062316241) (16042558997851770682348262260388644949531494140625) := rfl
  have hBridge3 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt4 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge8 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge10 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge9.trans hBridge8
  have hInt11 : (16042558997851770682348262260388644949531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64255523718309498740902007706178134242592207292341096215778079986572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1527493347690948020944771040893105406062316241 : Int) * (39083159387272518976329 : Int) * (64255523718309498740902007706178134242592207292341096215778079986572265625 : Int) = (59699265970803800843178795345974550870034334584575702559779991259289 : Int) * 16042558997851770682348262260388644949531494140625 * 4005316341795210897015625 := rfl
  have hBridge15 : (q11EdgeS001G005082P07LogP2 * (q11EdgeS001G005082P07LogY ^ 2)) = N3.frac (59699265970803800843178795345974550870034334584575702559779991259289) (64255523718309498740902007706178134242592207292341096215778079986572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64255523718309498740902007706178134242592207292341096215778079986572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64255523718309498740902007706178134242592207292341096215778079986572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59699265970803800843178795345974550870034334584575702559779991259289 : Int) * 64255523718309498740902007706178134242592207292341096215778079986572265625 = (59699265970803800843178795345974550870034334584575702559779991259289 : Int) * 64255523718309498740902007706178134242592207292341096215778079986572265625 := rfl
  have hBridge19 : (q11EdgeS001G005082P07LogP2 * (q11EdgeS001G005082P07LogY ^ 2)) = q11EdgeS001G005082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 2 q11EdgeS001G005082P07LogP2 q11EdgeS001G005082P07LogP3 q11EdgeS001G005082P07LogP2_exact hBridge19
theorem q11EdgeS001G005082P07LogP4_exact : (q11EdgeS001G005082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P07LogP4 := by
  have hBridge1 : q11EdgeS001G005082P07LogP4 = N3.frac (2333235927240099419709318006452462652869295794725445908093456545974656059441281005892370081) (257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625) := rfl
  have hBridge2 : q11EdgeS001G005082P07LogP3 = N3.frac (59699265970803800843178795345974550870034334584575702559779991259289) (64255523718309498740902007706178134242592207292341096215778079986572265625) := rfl
  have hBridge3 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt4 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge8 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge10 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge9.trans hBridge8
  have hInt11 : (64255523718309498740902007706178134242592207292341096215778079986572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59699265970803800843178795345974550870034334584575702559779991259289 : Int) * (39083159387272518976329 : Int) * (257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625 : Int) = (2333235927240099419709318006452462652869295794725445908093456545974656059441281005892370081 : Int) * 64255523718309498740902007706178134242592207292341096215778079986572265625 * 4005316341795210897015625 := rfl
  have hBridge15 : (q11EdgeS001G005082P07LogP3 * (q11EdgeS001G005082P07LogY ^ 2)) = N3.frac (2333235927240099419709318006452462652869295794725445908093456545974656059441281005892370081) (257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2333235927240099419709318006452462652869295794725445908093456545974656059441281005892370081 : Int) * 257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625 = (2333235927240099419709318006452462652869295794725445908093456545974656059441281005892370081 : Int) * 257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625 := rfl
  have hBridge19 : (q11EdgeS001G005082P07LogP3 * (q11EdgeS001G005082P07LogY ^ 2)) = q11EdgeS001G005082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 3 q11EdgeS001G005082P07LogP3 q11EdgeS001G005082P07LogP4 q11EdgeS001G005082P07LogP3_exact hBridge19
theorem q11EdgeS001G005082P07LogP5_exact : (q11EdgeS001G005082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P07LogP5 := by
  have hBridge1 : q11EdgeS001G005082P07LogP5 = N3.frac (91190231632435391704651001875310062570616692562664480495277198514567666627621189115643980918323320458625746812649) (1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625) := rfl
  have hBridge2 : q11EdgeS001G005082P07LogP4 = N3.frac (2333235927240099419709318006452462652869295794725445908093456545974656059441281005892370081) (257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625) := rfl
  have hBridge3 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt4 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge8 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge10 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge9.trans hBridge8
  have hInt11 : (257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2333235927240099419709318006452462652869295794725445908093456545974656059441281005892370081 : Int) * (39083159387272518976329 : Int) * (1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625 : Int) = (91190231632435391704651001875310062570616692562664480495277198514567666627621189115643980918323320458625746812649 : Int) * 257363699199554808856699400920734849793703646510520354932602213390477978252636489927768707275390625 * 4005316341795210897015625 := rfl
  have hBridge15 : (q11EdgeS001G005082P07LogP4 * (q11EdgeS001G005082P07LogY ^ 2)) = N3.frac (91190231632435391704651001875310062570616692562664480495277198514567666627621189115643980918323320458625746812649) (1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91190231632435391704651001875310062570616692562664480495277198514567666627621189115643980918323320458625746812649 : Int) * 1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625 = (91190231632435391704651001875310062570616692562664480495277198514567666627621189115643980918323320458625746812649 : Int) * 1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625 := rfl
  have hBridge19 : (q11EdgeS001G005082P07LogP4 * (q11EdgeS001G005082P07LogY ^ 2)) = q11EdgeS001G005082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 4 q11EdgeS001G005082P07LogP4 q11EdgeS001G005082P07LogP5 q11EdgeS001G005082P07LogP4_exact hBridge19
theorem q11EdgeS001G005082P07LogP6_exact : (q11EdgeS001G005082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P07LogP6 := by
  have hBridge1 : q11EdgeS001G005082P07LogP6 = N3.frac (3564002357452772681548328423042560704831618895860610775931888482200949285262284610768544743472201976763019882311101006005669240028785521) (4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625) := rfl
  have hBridge2 : q11EdgeS001G005082P07LogP5 = N3.frac (91190231632435391704651001875310062570616692562664480495277198514567666627621189115643980918323320458625746812649) (1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625) := rfl
  have hBridge3 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hInt4 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge8 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge10 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge9.trans hBridge8
  have hInt11 : (1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91190231632435391704651001875310062570616692562664480495277198514567666627621189115643980918323320458625746812649 : Int) * (39083159387272518976329 : Int) * (4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625 : Int) = (3564002357452772681548328423042560704831618895860610775931888482200949285262284610768544743472201976763019882311101006005669240028785521 : Int) * 1030823030188843913938607107184322258560827808222872629746500029805090321296176873369825687099157521546818315982818603515625 * 4005316341795210897015625 := rfl
  have hBridge15 : (q11EdgeS001G005082P07LogP5 * (q11EdgeS001G005082P07LogY ^ 2)) = N3.frac (3564002357452772681548328423042560704831618895860610775931888482200949285262284610768544743472201976763019882311101006005669240028785521) (4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3564002357452772681548328423042560704831618895860610775931888482200949285262284610768544743472201976763019882311101006005669240028785521 : Int) * 4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625 = (3564002357452772681548328423042560704831618895860610775931888482200949285262284610768544743472201976763019882311101006005669240028785521 : Int) * 4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625 := rfl
  have hBridge19 : (q11EdgeS001G005082P07LogP5 * (q11EdgeS001G005082P07LogY ^ 2)) = q11EdgeS001G005082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07LogY ^ 2) 5 q11EdgeS001G005082P07LogP5 q11EdgeS001G005082P07LogP6 q11EdgeS001G005082P07LogP5_exact hBridge19
def q11EdgeS001G005082P07LogPositive : QI := ⟨((272094729781 : Rat) / 549755813888), ((544189459565 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P07LogPositive_exact : logPos q11EdgeS001G005082P07LogArgument q11EdgeS001G005082P07LogK = q11EdgeS001G005082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P07LogArgument q11EdgeS001G005082P07LogK q11EdgeS001G005082P07LogDown q11EdgeS001G005082P07LogUp q11EdgeS001G005082P07LogY q11EdgeS001G005082P07LogH0 q11EdgeS001G005082P07LogP6 q11EdgeS001G005082P07LogPositive
    q11EdgeS001G005082P07LogDown_exact q11EdgeS001G005082P07LogUp_exact q11EdgeS001G005082P07LogY_exact q11EdgeS001G005082P07LogH0_exact q11EdgeS001G005082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P07LogDown = N3.frac (901817016349) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082P07LogUp = N3.frac (450908508175) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G005082P07LogY = N3.frac (-197694611427) (2001328644125) := rfl
  have hBridge7 : q11EdgeS001G005082P07LogH0 = N3.frac (79633065834607811970889503701180663043582263404649708816720513769342711779536796112807634063241365867816133070686629359516668) (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125) := rfl
  have hBridge8 : q11EdgeS001G005082P07LogP6 = N3.frac (3564002357452772681548328423042560704831618895860610775931888482200949285262284610768544743472201976763019882311101006005669240028785521) (4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901817016349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901817016348 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001328644125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001328644124 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197694611427 : Int) * 1 < (0 : Int) * 2001328644125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197694611426 rfl
  have hBridge16 : q11EdgeS001G005082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082P07LogY) = N3.frac (197694611427) (2001328644125) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197694611427) (2001328644125))
  have hInt18 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197694611427 : Int) * (79633065834607811970889503701180663043582263404649708816720513769342711779536796112807634063241365867816133070686629359516668 : Int) * (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 : Int) = (-15743028006913500836523679469757789501527214729891386249570257930090010510449982597570029274131710969350651072491117515314017564789765236 : Int) * 2001328644125 * 79373373324540981373272747253192813909183741233161192490480502294991954739805619249476577906635129159105010330677032470703125 := rfl
  have hBridge22 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0) = N3.frac (-15743028006913500836523679469757789501527214729891386249570257930090010510449982597570029274131710969350651072491117515314017564789765236) (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15743028006913500836523679469757789501527214729891386249570257930090010510449982597570029274131710969350651072491117515314017564789765236 : Int) * (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 : Int) = (-31486056013827001673047358939515579003054429459782772499140515860180021020899965195140058548263421938701302144982235030628035129579530472 : Int) * 1 * 158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) = N3.frac (-31486056013827001673047358939515579003054429459782772499140515860180021020899965195140058548263421938701302144982235030628035129579530472) (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8263030325725946380684993975104292763097992723946095741716926869566677932408054834488639902079391186915738057158526747343979632471515287761576473712921142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197694611427 : Int) * (3564002357452772681548328423042560704831618895860610775931888482200949285262284610768544743472201976763019882311101006005669240028785521 : Int) * (8263030325725946380684993975104292763097992723946095741716926869566677932408054834488639902079391186915738057158526747343979632471515287761576473712921142578125 : Int) = (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467 : Int) * 2001328644125 * 4128772328314234550897535975226915688013621546379262759614766711256260865020139204264106111273135769402696904578551384722828515805304050445556640625 := rfl
  have hBridge32 : ((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) = N3.frac (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467) (8263030325725946380684993975104292763097992723946095741716926869566677932408054834488639902079391186915738057158526747343979632471515287761576473712921142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001328644125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197694611427 : Int) * (-197694611427 : Int) * (4005316341795210897015625 : Int) = (39083159387272518976329 : Int) * 2001328644125 * 2001328644125 := rfl
  have hBridge37 : (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) = N3.frac (39083159387272518976329) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082P07LogY ^ 2) = (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogY) := pow_two q11EdgeS001G005082P07LogY
  have hBridge39 : (q11EdgeS001G005082P07LogY ^ 2) = N3.frac (39083159387272518976329) (4005316341795210897015625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4005316341795210897015625 - (39083159387272518976329 : Int) * 1) * (4005316341795210897015625 : Int) = (3966233182407938378039296 : Int) * 1 * 4005316341795210897015625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2)) = N3.frac (3966233182407938378039296) (4005316341795210897015625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8263030325725946380684993975104292763097992723946095741716926869566677932408054834488639902079391186915738057158526747343979632471515287761576473712921142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4005316341795210897015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8182401155971662463803847806930393105537579088605166749523284651974808547753011331031029646820543966974232554805159979263719936000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3966233182407938378039296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467 : Int) * 4005316341795210897015625 * (8182401155971662463803847806930393105537579088605166749523284651974808547753011331031029646820543966974232554805159979263719936000000000000000000000000000000000 : Int) = (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467 : Int) * 8263030325725946380684993975104292763097992723946095741716926869566677932408054834488639902079391186915738057158526747343979632471515287761576473712921142578125 * (3966233182407938378039296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))) = N3.frac (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467) (8182401155971662463803847806930393105537579088605166749523284651974808547753011331031029646820543966974232554805159979263719936000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8182401155971662463803847806930393105537579088605166749523284651974808547753011331031029646820543966974232554805159979263719936000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467 : Int) * (4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000 : Int) = (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467 : Int) * 1 * 8182401155971662463803847806930393105537579088605166749523284651974808547753011331031029646820543966974232554805159979263719936000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2)))) = N3.frac (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467) (4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G005082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G005082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G005082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450908508175 : Int) * 1099511627776 - (901817016349 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G005082P07LogUp - q11EdgeS001G005082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901817016349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901817016349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901817016349 : Int) = (1 : Int) * 1099511627776 * (901817016349 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082P07LogUp - q11EdgeS001G005082P07LogDown) / q11EdgeS001G005082P07LogDown) = N3.frac (1) (901817016349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31486056013827001673047358939515579003054429459782772499140515860180021020899965195140058548263421938701302144982235030628035129579530472 : Int) * 4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000 - (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467 : Int) * 158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625) * (63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 : Int) = (-12488104014530418140976691560492509069901928781818306289550980698175710665198757580922386631256554865596154341329642231184495092785147564023782753597300973269163 : Int) * 158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 * 4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) = N3.frac (-12488104014530418140976691560492509069901928781818306289550980698175710665198757580922386631256554865596154341329642231184495092785147564023782753597300973269163) (63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12488104014530418140976691560492509069901928781818306289550980698175710665198757580922386631256554865596154341329642231184495092785147564023782753597300973269163 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000) * (63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 : Int) = (31183279829805484465914171949489168445498631256097694091039111728098720514406685260970491392433988664536333212800499288878871525290811150202043313705099026730837 : Int) * 63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) + ((q11EdgeS001G005082P07LogK : Rat) * L2.lo)) = N3.frac (31183279829805484465914171949489168445498631256097694091039111728098720514406685260970491392433988664536333212800499288878871525290811150202043313705099026730837) (63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31486056013827001673047358939515579003054429459782772499140515860180021020899965195140058548263421938701302144982235030628035129579530472 : Int) * 4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000 + (704584061181537852782457600314778711624746139080514226102743657307013474680460733904169392895000364572226498896568384110839573766577147868818748467 : Int) * 158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625) * (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Int) = (-62440520072543584759461500973134046879061167987501320542336504300058730802768507829511142203261532241474941650504088275092403932772668525758860887214706779081897 : Int) * 158852205615231045839768827774046192338060137727657344854541475627785199557198547138610959777831013881085881723587983287870883941650390625 * 4091200577985831231901923903465196552768789544302583374761642325987404273876505665515514823410271983487116277402579989631859968000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) = N3.frac (-62440520072543584759461500973134046879061167987501320542336504300058730802768507829511142203261532241474941650504088275092403932772668525758860887214706779081897) (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901817016349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62440520072543584759461500973134046879061167987501320542336504300058730802768507829511142203261532241474941650504088275092403932772668525758860887214706779081897 : Int) * 901817016349 + (1 : Int) * 315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000) * (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Int) = (-62440520072194265065117879903634816685658398132174449979714273746026372651141285556993509465295939434505108367721989896867695068772668525758860887214706779081897 : Int) * 315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 * 901817016349 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) + ((q11EdgeS001G005082P07LogUp - q11EdgeS001G005082P07LogDown) / q11EdgeS001G005082P07LogDown)) = N3.frac (-62440520072194265065117879903634816685658398132174449979714273746026372651141285556993509465295939434505108367721989896867695068772668525758860887214706779081897) (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62440520072194265065117879903634816685658398132174449979714273746026372651141285556993509465295939434505108367721989896867695068772668525758860887214706779081897 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000) * (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Int) = (155916399149485247969651460090778479896200850197972372057799385180257082166742575111571910782245269152402024044331308646177645974967123704571922666833293220918103 : Int) * 315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) + ((q11EdgeS001G005082P07LogUp - q11EdgeS001G005082P07LogDown) / q11EdgeS001G005082P07LogDown)) + ((q11EdgeS001G005082P07LogK : Rat) * L2.hi)) = N3.frac (155916399149485247969651460090778479896200850197972372057799385180257082166742575111571910782245269152402024044331308646177645974967123704571922666833293220918103) (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544189459562 : Int) * 63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 ≤ (31183279829805484465914171949489168445498631256097694091039111728098720514406685260970491392433988664536333212800499288878871525290811150202043313705099026730837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58622864806023786902463373829619440805904970873953053064852049189182916319017413479020729176108769181334296662281919295623463687659475133150440512095925684928512 rfl
  have hInt115 : (31183279829805484465914171949489168445498631256097694091039111728098720514406685260970491392433988664536333212800499288878871525290811150202043313705099026730837 : Int) * 1099511627776 < ((544189459562 : Int)+1) * 63004488900981800971289628113364026912639358982259783971329291820206025817698187248938928280518188545701590671999731840330643507200000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4381624094958014068826254283744586106734388108306730906477242631023109498680773769918199104409419364367294009717812544707179819540524866849559487904074315071487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) + ((q11EdgeS001G005082P07LogK : Rat) * L2.lo))) = N3.frac (544189459562) 1099511627776 := root129_rdn_cert (544189459562 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544189459565 : Int)-1) * 315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 < (155916399149485247969651460090778479896200850197972372057799385180257082166742575111571910782245269152402024044331308646177645974967123704571922666833293220918103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166454049782910916136393499762867292451030141901515824392660366960271285173619871182397293044770562286419668286766220142389018194630024675865156562369402716028927 rfl
  have hInt119 : (155916399149485247969651460090778479896200850197972372057799385180257082166742575111571910782245269152402024044331308646177645974967123704571922666833293220918103 : Int) * 1099511627776 ≤ (544189459565 : Int) * 315022444504909004856448140566820134563196794911298919856646459101030129088490936244694641402590942728507953359998659201653217536000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148568394721998088720054640803952842112166653009783095463986092140758843914871065062297348357820380442088285073232439059264199341369975324134843437630597283971072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) + ((q11EdgeS001G005082P07LogUp - q11EdgeS001G005082P07LogDown) / q11EdgeS001G005082P07LogDown)) + ((q11EdgeS001G005082P07LogK : Rat) * L2.hi))) = N3.frac (544189459565) 1099511627776 := root129_rup_cert (544189459565 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082P07LogPositive.lo = N3.frac (272094729781) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G005082P07LogPositive.hi = N3.frac (544189459565) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544189459562 : Int) * 549755813888 = (272094729781 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) + ((q11EdgeS001G005082P07LogK : Rat) * L2.lo))) = q11EdgeS001G005082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544189459565 : Int) * 1099511627776 = (544189459565 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082P07LogY * q11EdgeS001G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P07LogY) * q11EdgeS001G005082P07LogP6) / ((1 : Rat) - (q11EdgeS001G005082P07LogY ^ 2))))) + ((q11EdgeS001G005082P07LogUp - q11EdgeS001G005082P07LogDown) / q11EdgeS001G005082P07LogDown)) + ((q11EdgeS001G005082P07LogK : Rat) * L2.hi))) = q11EdgeS001G005082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082P07LogValue : QI := ⟨((272094729781 : Rat) / 549755813888), ((544189459565 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P07LogValue_exact : logI q11EdgeS001G005082P07LogArgument = q11EdgeS001G005082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P07LogArgument q11EdgeS001G005082P07LogK q11EdgeS001G005082P07LogPositive q11EdgeS001G005082P07LogValue q11EdgeS001G005082P07LogK_exact q11EdgeS001G005082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P07LogArgument = N3.frac (642342528489816452439161001156506851052249) (391577818052676363145262947323554906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391577818052676363145262947323554906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391577818052676363145262947323554906640624 rfl
  have hInt7 : (0 : Int) * 391577818052676363145262947323554906640625 < (642342528489816452439161001156506851052249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642342528489816452439161001156506851052248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P07LogPositive.lo = N3.frac (272094729781) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G005082P07LogPositive.hi = N3.frac (544189459565) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082P07LogValue.lo = N3.frac (272094729781) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G005082P07LogValue.hi = N3.frac (544189459565) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272094729781 : Int) * 549755813888 = (272094729781 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G005082P07LogPositive.lo = q11EdgeS001G005082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544189459565 : Int) * 1099511627776 = (544189459565 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082P07LogPositive.hi = q11EdgeS001G005082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P07AtanMagnitude : Rat := ((799903565159001697307 : Rat) / 49968139206250000000)
def q11EdgeS001G005082P07AtanReduced : Rat := ((49968139206250000000 : Rat) / 799903565159001697307)
def q11EdgeS001G005082P07AtanRatio : Rat := ((49968139206250000000 : Rat) / 799903565159001697307)
def q11EdgeS001G005082P07AtanDown : Rat := ((68683967003 : Rat) / 1099511627776)
def q11EdgeS001G005082P07AtanUp : Rat := ((17170991751 : Rat) / 274877906944)
def q11EdgeS001G005082P07AtanIndex : Nat := 0
theorem q11EdgeS001G005082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P07AtanArgument = q11EdgeS001G005082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P07AtanArgument = N3.frac (799903565159001697307) (49968139206250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49968139206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49968139206249999999 rfl
  have hInt5 : (0 : Int) * 49968139206250000000 ≤ (799903565159001697307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799903565159001697307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P07AtanMagnitude = N3.frac (799903565159001697307) (49968139206250000000) := rfl
  have hInt8 : (49968139206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49968139206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799903565159001697307 : Int) * 49968139206250000000 = (799903565159001697307 : Int) * 49968139206250000000 := rfl
  have hBridge11 : q11EdgeS001G005082P07AtanArgument = q11EdgeS001G005082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P07AtanMagnitude = q11EdgeS001G005082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P07AtanMagnitude = N3.frac (799903565159001697307) (49968139206250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49968139206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49968139206249999999 rfl
  have hInt5 : (1 : Int) * 49968139206250000000 < (799903565159001697307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749935425952751697306 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49968139206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49968139206250000000 * (799903565159001697307 : Int) = (49968139206250000000 : Int) * 1 * (799903565159001697307 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P07AtanMagnitude) = N3.frac (49968139206250000000) (799903565159001697307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P07AtanReduced = N3.frac (49968139206250000000) (799903565159001697307) := rfl
  have hInt14 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49968139206250000000 : Int) * 799903565159001697307 = (49968139206250000000 : Int) * 799903565159001697307 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P07AtanMagnitude) = q11EdgeS001G005082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P07AtanIndex_exact : atIdx q11EdgeS001G005082P07AtanReduced = q11EdgeS001G005082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P07AtanReduced = N3.frac (49968139206250000000) (799903565159001697307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799903565159001697307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799903565159001697306 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49968139206250000000 : Int) * 8 < (1 : Int) * 799903565159001697307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400158451509001697306 rfl
  have hBridge13 : q11EdgeS001G005082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P07AtanIndex]
theorem q11EdgeS001G005082P07AtanRatio_exact : (q11EdgeS001G005082P07AtanReduced - (q11EdgeS001G005082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P07AtanReduced * ((q11EdgeS001G005082P07AtanIndex : Rat) / 4)) = q11EdgeS001G005082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P07AtanReduced = N3.frac (49968139206250000000) (799903565159001697307) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49968139206250000000 : Int) * 1 - (0 : Int) * 799903565159001697307) * (799903565159001697307 : Int) = (49968139206250000000 : Int) * 799903565159001697307 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P07AtanReduced - ((q11EdgeS001G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (49968139206250000000) (799903565159001697307) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49968139206250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799903565159001697307 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P07AtanReduced * ((q11EdgeS001G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P07AtanReduced * ((q11EdgeS001G005082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49968139206250000000 : Int) * 1 * (799903565159001697307 : Int) = (49968139206250000000 : Int) * 799903565159001697307 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P07AtanReduced - ((q11EdgeS001G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P07AtanReduced * ((q11EdgeS001G005082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49968139206250000000) (799903565159001697307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P07AtanRatio = N3.frac (49968139206250000000) (799903565159001697307) := rfl
  have hInt35 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799903565159001697307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49968139206250000000 : Int) * 799903565159001697307 = (49968139206250000000 : Int) * 799903565159001697307 := rfl
  have hBridge38 : ((q11EdgeS001G005082P07AtanReduced - ((q11EdgeS001G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P07AtanReduced * ((q11EdgeS001G005082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P07AtanDown_exact : rdn q11EdgeS001G005082P07AtanRatio = q11EdgeS001G005082P07AtanDown := by
  have hBridge1 : q11EdgeS001G005082P07AtanRatio = N3.frac (49968139206250000000) (799903565159001697307) := rfl
  have hInt2 : 0 < (799903565159001697307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68683967003 : Int) * 799903565159001697307 ≤ (49968139206250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638769066545018039079 rfl
  have hInt4 : (49968139206250000000 : Int) * 1099511627776 < ((68683967003 : Int)+1) * 799903565159001697307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161134498613983658227 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P07AtanRatio) = N3.frac (68683967003) 1099511627776 := root129_rdn_cert (68683967003 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68683967003 : Int) * 1099511627776 = (68683967003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P07AtanRatio) = q11EdgeS001G005082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P07AtanUp_exact : rup q11EdgeS001G005082P07AtanRatio = q11EdgeS001G005082P07AtanUp := by
  have hBridge1 : q11EdgeS001G005082P07AtanRatio = N3.frac (49968139206250000000) (799903565159001697307) := rfl
  have hInt2 : 0 < (799903565159001697307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68683967004 : Int)-1) * 799903565159001697307 < (49968139206250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638769066545018039078 rfl
  have hInt4 : (49968139206250000000 : Int) * 1099511627776 ≤ (68683967004 : Int) * 799903565159001697307 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161134498613983658228 rfl
  have hBridge5 : (rup q11EdgeS001G005082P07AtanRatio) = N3.frac (68683967004) 1099511627776 := root129_rup_cert (68683967004 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P07AtanUp = N3.frac (17170991751) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68683967004 : Int) * 274877906944 = (17170991751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P07AtanRatio) = q11EdgeS001G005082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P07AtanH0 : Rat := ((8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G005082P07AtanH1 : Rat := ((2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G005082P07AtanH2 : Rat := ((1221022506316616781825585961783734396919308053789759536607792952350330445613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G005082P07AtanH3 : Rat := ((144250926039400064786332468126159274227290563143759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G005082P07AtanH4 : Rat := ((13255726629851498186549855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G005082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P07AtanP1 : Rat := ((4717487323269192802009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G005082P07AtanP2 : Rat := ((22254686645205533590913077628467456674436081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G005082P07AtanP3 : Rat := ((104986202132085304900438261340259993687272837617962420524358886729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G005082P07AtanP4 : Rat := ((495271077676289527346626568165199584086066445366216862754113825896666576223899354638561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G005082P07AtanP5 : Rat := ((2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G005082P07AtanP6 : Rat := ((11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G005082P07AtanH6_exact : hsum (-q11EdgeS001G005082P07AtanDown ^ 2) 6 0 = q11EdgeS001G005082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge8 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (-4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P07AtanH5_exact : hsum (-q11EdgeS001G005082P07AtanDown ^ 2) 5 1 = q11EdgeS001G005082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge8 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (-4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4717487323269192802009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH6)) = q11EdgeS001G005082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P07AtanDown ^ 2) 5 0 q11EdgeS001G005082P07AtanH6 q11EdgeS001G005082P07AtanH5 q11EdgeS001G005082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9dd2434daa143969 : q11EdgeS001G005082P07AtanH4 = N3.frac (13255726629851498186549855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanH4_exact : hsum (-q11EdgeS001G005082P07AtanDown ^ 2) 4 2 = q11EdgeS001G005082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge8 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (-4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P07AtanH4 = N3.frac (13255726629851498186549855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9dd2434daa143969
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4717487323269192802009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4717487323269192802009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH5) = N3.frac (-4717487323269192802009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4717487323269192802009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13255726629851498186549855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH5)) = N3.frac (13255726629851498186549855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13255726629851498186549855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13255726629851498186549855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH5)) = q11EdgeS001G005082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P07AtanDown ^ 2) 4 1 q11EdgeS001G005082P07AtanH5 q11EdgeS001G005082P07AtanH4 q11EdgeS001G005082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_997f2fa08e46deb4 : q11EdgeS001G005082P07AtanH3 = N3.frac (144250926039400064786332468126159274227290563143759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanH3_exact : hsum (-q11EdgeS001G005082P07AtanDown ^ 2) 3 3 = q11EdgeS001G005082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge8 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (-4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P07AtanH3 = N3.frac (144250926039400064786332468126159274227290563143759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_997f2fa08e46deb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P07AtanH4 = N3.frac (13255726629851498186549855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9dd2434daa143969
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4717487323269192802009 : Int) * (13255726629851498186549855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-62533722337046302261761473250392102663822658695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH4) = N3.frac (-62533722337046302261761473250392102663822658695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-62533722337046302261761473250392102663822658695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144250926039400064786332468126159274227290563143759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH4)) = N3.frac (144250926039400064786332468126159274227290563143759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144250926039400064786332468126159274227290563143759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144250926039400064786332468126159274227290563143759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH4)) = q11EdgeS001G005082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P07AtanDown ^ 2) 3 2 q11EdgeS001G005082P07AtanH4 q11EdgeS001G005082P07AtanH3 q11EdgeS001G005082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_adf6a2da51cd96f2 : q11EdgeS001G005082P07AtanH2 = N3.frac (1221022506316616781825585961783734396919308053789759536607792952350330445613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanH2_exact : hsum (-q11EdgeS001G005082P07AtanDown ^ 2) 2 4 = q11EdgeS001G005082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge8 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (-4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P07AtanH2 = N3.frac (1221022506316616781825585961783734396919308053789759536607792952350330445613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adf6a2da51cd96f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P07AtanH3 = N3.frac (144250926039400064786332468126159274227290563143759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_997f2fa08e46deb4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4717487323269192802009 : Int) * (144250926039400064786332468126159274227290563143759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-680501914960711715127841246221626909827657349008880274096029029091011831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH3) = N3.frac (-680501914960711715127841246221626909827657349008880274096029029091011831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-680501914960711715127841246221626909827657349008880274096029029091011831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221022506316616781825585961783734396919308053789759536607792952350330445613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH3)) = N3.frac (1221022506316616781825585961783734396919308053789759536607792952350330445613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221022506316616781825585961783734396919308053789759536607792952350330445613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221022506316616781825585961783734396919308053789759536607792952350330445613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH3)) = q11EdgeS001G005082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P07AtanDown ^ 2) 2 3 q11EdgeS001G005082P07AtanH3 q11EdgeS001G005082P07AtanH2 q11EdgeS001G005082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eac3ced9910dbc63 : q11EdgeS001G005082P07AtanH1 = N3.frac (2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanH1_exact : hsum (-q11EdgeS001G005082P07AtanDown ^ 2) 1 5 = q11EdgeS001G005082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge8 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (-4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P07AtanH1 = N3.frac (2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eac3ced9910dbc63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P07AtanH2 = N3.frac (1221022506316616781825585961783734396919308053789759536607792952350330445613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adf6a2da51cd96f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4717487323269192802009 : Int) * (1221022506316616781825585961783734396919308053789759536607792952350330445613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5760158194975017562302680544978231196446744651671535033638723536771208127748776538850625051636517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH2) = N3.frac (-5760158194975017562302680544978231196446744651671535033638723536771208127748776538850625051636517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5760158194975017562302680544978231196446744651671535033638723536771208127748776538850625051636517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH2)) = N3.frac (2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH2)) = q11EdgeS001G005082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P07AtanDown ^ 2) 1 4 q11EdgeS001G005082P07AtanH2 q11EdgeS001G005082P07AtanH1 q11EdgeS001G005082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_84c63442696f4bae : q11EdgeS001G005082P07AtanH0 = N3.frac (8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanH0_exact : hsum (-q11EdgeS001G005082P07AtanDown ^ 2) 0 6 = q11EdgeS001G005082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge8 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (-4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P07AtanH0 = N3.frac (8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84c63442696f4bae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P07AtanH1 = N3.frac (2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eac3ced9910dbc63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4717487323269192802009 : Int) * (2461304868293676127603947390080854461169676978670262414255194333497892575148891058737670585360108763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11611174514876167327133719556950226094920834644349097569805923021354415337897835319503815953456982626708418341204964904867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH1) = N3.frac (-11611174514876167327133719556950226094920834644349097569805923021354415337897835319503815953456982626708418341204964904867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11611174514876167327133719556950226094920834644349097569805923021354415337897835319503815953456982626708418341204964904867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH1)) = N3.frac (8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P07AtanDown ^ 2)) * q11EdgeS001G005082P07AtanH1)) = q11EdgeS001G005082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P07AtanDown ^ 2) 0 5 q11EdgeS001G005082P07AtanH1 q11EdgeS001G005082P07AtanH0 q11EdgeS001G005082P07AtanH1_exact hBridge33
theorem q11EdgeS001G005082P07AtanP0_exact : (q11EdgeS001G005082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6849d73c1118a9bc : q11EdgeS001G005082P07AtanP1 = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanP1_exact : (q11EdgeS001G005082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P07AtanP1 = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6849d73c1118a9bc
  have hBridge2 : q11EdgeS001G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge10 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4717487323269192802009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P07AtanP0 * (q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4717487323269192802009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4717487323269192802009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P07AtanP0 * (q11EdgeS001G005082P07AtanDown ^ 2)) = q11EdgeS001G005082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07AtanDown ^ 2) 0 q11EdgeS001G005082P07AtanP0 q11EdgeS001G005082P07AtanP1 q11EdgeS001G005082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_331b8d6389c32c0d : q11EdgeS001G005082P07AtanP2 = N3.frac (22254686645205533590913077628467456674436081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanP2_exact : (q11EdgeS001G005082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P07AtanP2 = N3.frac (22254686645205533590913077628467456674436081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_331b8d6389c32c0d
  have hBridge2 : q11EdgeS001G005082P07AtanP1 = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6849d73c1118a9bc
  have hBridge3 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge10 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4717487323269192802009 : Int) * (4717487323269192802009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22254686645205533590913077628467456674436081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P07AtanP1 * (q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (22254686645205533590913077628467456674436081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22254686645205533590913077628467456674436081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22254686645205533590913077628467456674436081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P07AtanP1 * (q11EdgeS001G005082P07AtanDown ^ 2)) = q11EdgeS001G005082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07AtanDown ^ 2) 1 q11EdgeS001G005082P07AtanP1 q11EdgeS001G005082P07AtanP2 q11EdgeS001G005082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00e2b00dfca33b97 : q11EdgeS001G005082P07AtanP3 = N3.frac (104986202132085304900438261340259993687272837617962420524358886729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanP3_exact : (q11EdgeS001G005082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P07AtanP3 = N3.frac (104986202132085304900438261340259993687272837617962420524358886729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00e2b00dfca33b97
  have hBridge2 : q11EdgeS001G005082P07AtanP2 = N3.frac (22254686645205533590913077628467456674436081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_331b8d6389c32c0d
  have hBridge3 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge10 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22254686645205533590913077628467456674436081 : Int) * (4717487323269192802009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (104986202132085304900438261340259993687272837617962420524358886729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P07AtanP2 * (q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (104986202132085304900438261340259993687272837617962420524358886729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104986202132085304900438261340259993687272837617962420524358886729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (104986202132085304900438261340259993687272837617962420524358886729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P07AtanP2 * (q11EdgeS001G005082P07AtanDown ^ 2)) = q11EdgeS001G005082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07AtanDown ^ 2) 2 q11EdgeS001G005082P07AtanP2 q11EdgeS001G005082P07AtanP3 q11EdgeS001G005082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3424e870bea906a2 : q11EdgeS001G005082P07AtanP4 = N3.frac (495271077676289527346626568165199584086066445366216862754113825896666576223899354638561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanP4_exact : (q11EdgeS001G005082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P07AtanP4 = N3.frac (495271077676289527346626568165199584086066445366216862754113825896666576223899354638561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3424e870bea906a2
  have hBridge2 : q11EdgeS001G005082P07AtanP3 = N3.frac (104986202132085304900438261340259993687272837617962420524358886729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00e2b00dfca33b97
  have hBridge3 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge10 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104986202132085304900438261340259993687272837617962420524358886729 : Int) * (4717487323269192802009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (495271077676289527346626568165199584086066445366216862754113825896666576223899354638561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P07AtanP3 * (q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (495271077676289527346626568165199584086066445366216862754113825896666576223899354638561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (495271077676289527346626568165199584086066445366216862754113825896666576223899354638561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (495271077676289527346626568165199584086066445366216862754113825896666576223899354638561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P07AtanP3 * (q11EdgeS001G005082P07AtanDown ^ 2)) = q11EdgeS001G005082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07AtanDown ^ 2) 3 q11EdgeS001G005082P07AtanP3 q11EdgeS001G005082P07AtanP4 q11EdgeS001G005082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_407d565d1763864e : q11EdgeS001G005082P07AtanP5 = N3.frac (2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanP5_exact : (q11EdgeS001G005082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P07AtanP5 = N3.frac (2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_407d565d1763864e
  have hBridge2 : q11EdgeS001G005082P07AtanP4 = N3.frac (495271077676289527346626568165199584086066445366216862754113825896666576223899354638561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3424e870bea906a2
  have hBridge3 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge10 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (495271077676289527346626568165199584086066445366216862754113825896666576223899354638561 : Int) * (4717487323269192802009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P07AtanP4 * (q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P07AtanP4 * (q11EdgeS001G005082P07AtanDown ^ 2)) = q11EdgeS001G005082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07AtanDown ^ 2) 4 q11EdgeS001G005082P07AtanP4 q11EdgeS001G005082P07AtanP5 q11EdgeS001G005082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_74e9c34e93e7c28e : q11EdgeS001G005082P07AtanP6 = N3.frac (11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanP6_exact : (q11EdgeS001G005082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P07AtanP6 = N3.frac (11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_74e9c34e93e7c28e
  have hBridge2 : q11EdgeS001G005082P07AtanP5 = N3.frac (2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_407d565d1763864e
  have hBridge3 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68683967003 : Int) * (68683967003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4717487323269192802009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P07AtanDown ^ 2) = (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanDown) := pow_two q11EdgeS001G005082P07AtanDown
  have hBridge10 : (q11EdgeS001G005082P07AtanDown ^ 2) = N3.frac (4717487323269192802009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2336435030519767552089070128663105044569044710993649774354449271199278970878909277681820810289364027029669049 : Int) * (4717487323269192802009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P07AtanP5 * (q11EdgeS001G005082P07AtanDown ^ 2)) = N3.frac (11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P07AtanP5 * (q11EdgeS001G005082P07AtanDown ^ 2)) = q11EdgeS001G005082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P07AtanDown ^ 2) 5 q11EdgeS001G005082P07AtanP5 q11EdgeS001G005082P07AtanP6 q11EdgeS001G005082P07AtanP5_exact hBridge19
def q11EdgeS001G005082P07AtanSeries : QI := ⟨((9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Rat) / (45045 * 2 ^ 520)), ((9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G005082P07AtanShifted : QI := ⟨((9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Rat) / (45045 * 2 ^ 520)), ((9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G005082P07AtanPositive : QI := ⟨((4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G005082P07AtanValue : QI := ⟨((1658513990429 : Rat) / 1099511627776), ((1658513990431 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e6f7217b500a29b6 : q11EdgeS001G005082P07AtanSeries.lo = N3.frac (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_336701c9b1142aa4 : q11EdgeS001G005082P07AtanSeries.hi = N3.frac (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanSeries_exact : atser q11EdgeS001G005082P07AtanRatio = q11EdgeS001G005082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P07AtanRatio q11EdgeS001G005082P07AtanDown q11EdgeS001G005082P07AtanUp q11EdgeS001G005082P07AtanH0 q11EdgeS001G005082P07AtanP6 q11EdgeS001G005082P07AtanSeries
    q11EdgeS001G005082P07AtanDown_exact q11EdgeS001G005082P07AtanUp_exact q11EdgeS001G005082P07AtanH0_exact q11EdgeS001G005082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P07AtanDown = N3.frac (68683967003) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082P07AtanUp = N3.frac (17170991751) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G005082P07AtanH0 = N3.frac (8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84c63442696f4bae
  have hBridge7 : q11EdgeS001G005082P07AtanP6 = N3.frac (11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_74e9c34e93e7c28e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68683967003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68683967003 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68683967003 : Int) * (8935884653056262095830626211433485918457509737508910374388428747391989594950456904072217333162220603298696072544365099642973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (613752006653130408892550354582924448152600747468613191572979216390888035646096517419069711639958617563174393999562866757462764612819919 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanH0) = N3.frac (613752006653130408892550354582924448152600747468613191572979216390888035646096517419069711639958617563174393999562866757462764612819919) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68683967003 : Int) * (11022102638119073020464530157836392635049941814458585517635707134893272340311922535522440001998538351127533804069690451676252319441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (757041733900249661322533333092733173618322424841343436003344583427581187348676674157315364463314862163073559643489686095355880347187859405323 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanP6) = N3.frac (757041733900249661322533333092733173618322424841343436003344583427581187348676674157315364463314862163073559643489686095355880347187859405323) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (757041733900249661322533333092733173618322424841343436003344583427581187348676674157315364463314862163073559643489686095355880347187859405323 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (757041733900249661322533333092733173618322424841343436003344583427581187348676674157315364463314862163073559643489686095355880347187859405323 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanP6) / (13 : Rat)) = N3.frac (757041733900249661322533333092733173618322424841343436003344583427581187348676674157315364463314862163073559643489686095355880347187859405323) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((613752006653130408892550354582924448152600747468613191572979216390888035646096517419069711639958617563174393999562866757462764612819919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (757041733900249661322533333092733173618322424841343436003344583427581187348676674157315364463314862163073559643489686095355880347187859405323 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanH0) - ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanP6) / (13 : Rat))) = N3.frac (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((613752006653130408892550354582924448152600747468613191572979216390888035646096517419069711639958617563174393999562866757462764612819919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (757041733900249661322533333092733173618322424841343436003344583427581187348676674157315364463314862163073559643489686095355880347187859405323 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9645748419882369854649763931901296411922678703811087539973938372027520559391447413395500096593981097307420917483987746564203862794217477089453500562147966000867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanH0) + ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanP6) / (13 : Rat))) = N3.frac (9645748419882369854649763931901296411922678703811087539973938372027520559391447413395500096593981097307420917483987746564203862794217477089453500562147966000867) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17170991751 : Int) * 1099511627776 - (68683967003 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G005082P07AtanUp - q11EdgeS001G005082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9645748419882369854649763931901296411922678703811087539973938372027520559391447413395500096593981097307420917483987746564203862794217477089453500562147966000867 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanH0) + ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P07AtanUp - q11EdgeS001G005082P07AtanDown)) = N3.frac (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P07AtanSeries.lo = N3.frac (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6f7217b500a29b6
  have hBridge52 : q11EdgeS001G005082P07AtanSeries.hi = N3.frac (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_336701c9b1142aa4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanH0) - ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanP6) / (13 : Rat))) = q11EdgeS001G005082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanH0) + ((q11EdgeS001G005082P07AtanDown * q11EdgeS001G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P07AtanUp - q11EdgeS001G005082P07AtanDown)) = q11EdgeS001G005082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_39d53f4e49e55f9f : q11EdgeS001G005082P07AtanShifted.lo = N3.frac (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0dc60d769069a3f2 : q11EdgeS001G005082P07AtanShifted.hi = N3.frac (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanShifted_exact : atanS q11EdgeS001G005082P07AtanReduced = q11EdgeS001G005082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P07AtanReduced q11EdgeS001G005082P07AtanRatio q11EdgeS001G005082P07AtanIndex q11EdgeS001G005082P07AtanSeries q11EdgeS001G005082P07AtanShifted
    q11EdgeS001G005082P07AtanIndex_exact q11EdgeS001G005082P07AtanRatio_exact q11EdgeS001G005082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P07AtanSeries.lo = N3.frac (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6f7217b500a29b6
  have hBridge5 : q11EdgeS001G005082P07AtanSeries.hi = N3.frac (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_336701c9b1142aa4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P07AtanSeries.lo) = N3.frac (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P07AtanSeries.hi) = N3.frac (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P07AtanShifted.lo = N3.frac (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39d53f4e49e55f9f
  have hBridge17 : q11EdgeS001G005082P07AtanShifted.hi = N3.frac (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dc60d769069a3f2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P07AtanSeries.lo) = q11EdgeS001G005082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P07AtanSeries.hi) = q11EdgeS001G005082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_90d05534ff1b11b1 : q11EdgeS001G005082P07AtanPositive.lo = N3.frac (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2a3097b3522982a : q11EdgeS001G005082P07AtanPositive.hi = N3.frac (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P07AtanPositive_exact : atanP q11EdgeS001G005082P07AtanMagnitude = q11EdgeS001G005082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P07AtanMagnitude q11EdgeS001G005082P07AtanReduced q11EdgeS001G005082P07AtanShifted q11EdgeS001G005082P07AtanPositive
    q11EdgeS001G005082P07AtanReduced_exact q11EdgeS001G005082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P07AtanMagnitude = N3.frac (799903565159001697307) (49968139206250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49968139206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49968139206249999999 rfl
  have hInt7 : (1 : Int) * 49968139206250000000 < (799903565159001697307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749935425952751697306 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P07AtanShifted.lo = N3.frac (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39d53f4e49e55f9f
  have hBridge24 : q11EdgeS001G005082P07AtanShifted.hi = N3.frac (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dc60d769069a3f2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9645748420022989018098747801963880459138711880053533143310281997517971284637772283370636438952300285719915913324882150676567624122542931153927041373769806978787 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P07AtanShifted.hi) = N3.frac (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9645748419882364608350548003171143446766680371170194364999534221517509056213484260257871770264629187111945186711992956464435533410692836273202694550282287112477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P07AtanShifted.lo) = N3.frac (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P07AtanPositive.lo = N3.frac (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90d05534ff1b11b1
  have hBridge46 : q11EdgeS001G005082P07AtanPositive.hi = N3.frac (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2a3097b3522982a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P07AtanShifted.hi) = q11EdgeS001G005082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P07AtanShifted.lo) = q11EdgeS001G005082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P07AtanValue_exact : atanI q11EdgeS001G005082P07AtanArgument = q11EdgeS001G005082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P07AtanArgument q11EdgeS001G005082P07AtanMagnitude q11EdgeS001G005082P07AtanPositive q11EdgeS001G005082P07AtanValue
    q11EdgeS001G005082P07AtanMagnitude_exact q11EdgeS001G005082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P07AtanArgument = N3.frac (799903565159001697307) (49968139206250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49968139206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49968139206249999999 rfl
  have hInt7 : (0 : Int) * 49968139206250000000 ≤ (799903565159001697307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799903565159001697307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P07AtanPositive.lo = N3.frac (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90d05534ff1b11b1
  have hBridge10 : q11EdgeS001G005082P07AtanPositive.hi = N3.frac (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2a3097b3522982a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1658513990429 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 774485942368146070477077619592606255898960609726816062188273200698432987093988255486386329186130887187343161449723205635764828496483782593677872763165620160112748749737951232 rfl
  have hInt13 : (4448296545078257584959690241191139222423432494029260732275526245350126090355415438031894292129540834598637017853743856669739484294443082534447963842176659197296169890032718057 : Int) * 1099511627776 < ((1658513990429 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2174511656285488140217804978279377820333012209553381006657223992819373950086983051007951696990276167989890652280795662336438997925704368008065797742103218239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P07AtanPositive.lo) = N3.frac (1658513990429) 1099511627776 := root129_rdn_cert (1658513990429 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1658513990431 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 774595981449364654175917616516984975141308873188872728204776418867033593846841359376690190370449101030828434748271714227895401533297193445218453243925358265878453218101428223 rfl
  have hInt17 : (4448296545080939782731168166020511538762933508979438729330398797434817142007174052370011827728830531116154536357827056080836302676294721957940962856022209933106516355352030999 : Int) * 1099511627776 ≤ (1658513990431 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2174401617204269556518964981354999101090663946091324340640720774650773343334129947117647835805957954146405378982247153744308424888890957156525217261343480134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G005082P07AtanPositive.hi) = N3.frac (1658513990431) 1099511627776 := root129_rup_cert (1658513990431 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P07AtanValue.lo = N3.frac (1658513990429) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082P07AtanValue.hi = N3.frac (1658513990431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658513990429 : Int) * 1099511627776 = (1658513990429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P07AtanPositive.lo) = q11EdgeS001G005082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658513990431 : Int) * 1099511627776 = (1658513990431 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P07AtanPositive.hi) = q11EdgeS001G005082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P07 : EV := ⟨⟨((-231310411451 : Rat) / 274877906944), ((-925241645801 : Rat) / 1099511627776)⟩, ⟨((272094729781 : Rat) / 1099511627776), ((544189459565 : Rat) / 2199023255552)⟩, ⟨((1658513990429 : Rat) / 1099511627776), ((1658513990431 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082P07AtU_exact : edge q11EdgeS001G005082P07U q11EdgeS001G005082Y = q11EdgeS001G005082P07 := by
  refine q11Edge082_exact q11EdgeS001G005082P07U q11EdgeS001G005082Y q11EdgeS001G005082P07LogArgument q11EdgeS001G005082P07AtanArgument q11EdgeS001G005082P07LogValue q11EdgeS001G005082P07AtanValue q11EdgeS001G005082P07
    q11EdgeS001G005082P07LogArgument_exact q11EdgeS001G005082P07AtanArgument_exact q11EdgeS001G005082P07LogValue_exact q11EdgeS001G005082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P07U = N3.frac (799903565159001697307) (625761790182715105625) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (625761790182715105625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625761790182715105624 rfl
  have hInt18 : (0 : Int) * 625761790182715105625 ≤ (799903565159001697307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799903565159001697307 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P07LogValue.lo = N3.frac (272094729781) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G005082P07LogValue.hi = N3.frac (544189459565) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272094729781 : Int) * (1099511627776 : Int) = (272094729781 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.lo) = N3.frac (272094729781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544189459565 : Int) * (2199023255552 : Int) = (544189459565 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.hi) = N3.frac (544189459565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P07AtanValue.lo = N3.frac (1658513990429) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082P07AtanValue.hi = N3.frac (1658513990431) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272094729781 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827416897995 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.lo) - (1 : Rat)) = N3.frac (-827416897995) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625761790182715105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137606472904764172449001504768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799903565159001697307 : Int) * (-827416897995 : Int) * (137606472904764172449001504768000 : Int) = (-132370745315800508667339577039893 : Int) * 625761790182715105625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.lo) - (1 : Rat))) = N3.frac (-132370745315800508667339577039893) (137606472904764172449001504768000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1658513990429 : Int) * (8600404556547760778062594048 : Int) = (1035910724365868151962265625 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P07AtanValue.lo) = N3.frac (1035910724365868151962265625) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137606472904764172449001504768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137606472904764172449001504768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-132370745315800508667339577039893 : Int) * 8600404556547760778062594048 + (1035910724365868151962265625 : Int) * 137606472904764172449001504768000) * (137606472904764172449001504768000 : Int) = (-115796173725946618235943327039893 : Int) * 137606472904764172449001504768000 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P07AtanValue.lo)) = N3.frac (-115796173725946618235943327039893) (137606472904764172449001504768000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544189459565 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654833795987 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654833795987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625761790182715105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799903565159001697307 : Int) * (-1654833795987 : Int) * (1376064729047641724490015047680000 : Int) = (-1323707453155605375977918765307009 : Int) * 625761790182715105625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1323707453155605375977918765307009) (1376064729047641724490015047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1658513990431 : Int) * (8600404556547760778062594048 : Int) = (1035910724367117355442421875 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P07AtanValue.hi) = N3.frac (1035910724367117355442421875) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1323707453155605375977918765307009 : Int) * 8600404556547760778062594048 + (1035910724367117355442421875 : Int) * 1376064729047641724490015047680000) * (1376064729047641724490015047680000 : Int) = (-1157961737256866599107131265307009 : Int) * 1376064729047641724490015047680000 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P07AtanValue.hi)) = N3.frac (-1157961737256866599107131265307009) (1376064729047641724490015047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137606472904764172449001504768000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-925241645804 : Int) * 137606472904764172449001504768000 ≤ (-115796173725946618235943327039893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39486326123732383499005074604032 rfl
  have hInt80 : (-115796173725946618235943327039893 : Int) * 1099511627776 < ((-925241645804 : Int)+1) * 137606472904764172449001504768000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120146781031788949996430163967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P07AtanValue.lo))) = N3.frac (-925241645804) 1099511627776 := root129_rdn_cert (-925241645804 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376064729047641724490015047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-925241645801 : Int)-1) * 1376064729047641724490015047680000 < (-1157961737256866599107131265307009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501005816419846103776719867478015 rfl
  have hInt84 : (-1157961737256866599107131265307009 : Int) * 1099511627776 ≤ (-925241645801 : Int) * 1376064729047641724490015047680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 875058912627795620713295180201984 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P07AtanValue.hi))) = N3.frac (-925241645801) 1099511627776 := root129_rup_cert (-925241645801 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P07.g.lo = N3.frac (-231310411451) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-925241645804 : Int) * 274877906944 = (-231310411451 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P07AtanValue.lo))) = q11EdgeS001G005082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P07.g.hi = N3.frac (-925241645801) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-925241645801 : Int) * 1099511627776 = (-925241645801 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P07AtanValue.hi))) = q11EdgeS001G005082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P07.l.lo = N3.frac (272094729781) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272094729781 : Int) * 1099511627776 = (272094729781 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.lo) = q11EdgeS001G005082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P07.l.hi = N3.frac (544189459565) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544189459565 : Int) * 2199023255552 = (544189459565 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P07LogValue.hi) = q11EdgeS001G005082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P07.a.lo = N3.frac (1658513990429) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1658513990429 : Int) * 1099511627776 = (1658513990429 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082P07AtanValue.lo = q11EdgeS001G005082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P07.a.hi = N3.frac (1658513990431) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1658513990431 : Int) * 1099511627776 = (1658513990431 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082P07AtanValue.hi = q11EdgeS001G005082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P07_exact : edge (q11EdgeS001G005082X - pinnedEdge 7) q11EdgeS001G005082Y = q11EdgeS001G005082P07 := by
  rw [q11EdgeS001G005082P07U_exact]
  exact q11EdgeS001G005082P07AtU_exact

end Li2Lean.P0.Q11Data
end
