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
def q11EdgeS001G005082P03U : Rat := ((2225568920500718500239 : Rat) / 1251523580365430211250)
def q11EdgeS001G005082P03LogArgument : Rat := ((4963144279641674177372737210241593443057121 : Rat) / 1566311272210705452581051789294219626562500)
def q11EdgeS001G005082P03AtanArgument : Rat := ((2225568920500718500239 : Rat) / 99936278412500000000)
theorem q11EdgeS001G005082P03U_exact : q11EdgeS001G005082X - pinnedEdge 3 = q11EdgeS001G005082P03U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251523580365430211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (20 : Int) * 5006094321461720845000) * (1251523580365430211250 : Int) = (2225568920500718500239 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 3) = N3.frac (2225568920500718500239) (1251523580365430211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P03U = N3.frac (2225568920500718500239) (1251523580365430211250) := rfl
  have hInt9 : (1251523580365430211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251523580365430211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2225568920500718500239 : Int) * 1251523580365430211250 = (2225568920500718500239 : Int) * 1251523580365430211250 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 3) = q11EdgeS001G005082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P03LogArgument_exact : q11EdgeS001G005082P03U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P03LogArgument := by
  have hBridge1 : q11EdgeS001G005082P03U = N3.frac (2225568920500718500239) (1251523580365430211250) := rfl
  have hInt2 : (1251523580365430211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251523580365430211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566311272210705452581051789294219626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225568920500718500239 : Int) * (2225568920500718500239 : Int) * (1566311272210705452581051789294219626562500 : Int) = (4953157019898733463852580960241593443057121 : Int) * 1251523580365430211250 * 1251523580365430211250 := rfl
  have hBridge6 : (q11EdgeS001G005082P03U * q11EdgeS001G005082P03U) = N3.frac (4953157019898733463852580960241593443057121) (1566311272210705452581051789294219626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03U ^ 2) = (q11EdgeS001G005082P03U * q11EdgeS001G005082P03U) := pow_two q11EdgeS001G005082P03U
  have hBridge8 : (q11EdgeS001G005082P03U ^ 2) = N3.frac (4953157019898733463852580960241593443057121) (1566311272210705452581051789294219626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (1566311272210705452581051789294219626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566311272210705452581051789294219626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4953157019898733463852580960241593443057121 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 1566311272210705452581051789294219626562500) * (1566311272210705452581051789294219626562500 : Int) = (4963144279641674177372737210241593443057121 : Int) * 1566311272210705452581051789294219626562500 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P03U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (4963144279641674177372737210241593443057121) (1566311272210705452581051789294219626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P03LogArgument = N3.frac (4963144279641674177372737210241593443057121) (1566311272210705452581051789294219626562500) := rfl
  have hInt23 : (1566311272210705452581051789294219626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566311272210705452581051789294219626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4963144279641674177372737210241593443057121 : Int) * 1566311272210705452581051789294219626562500 = (4963144279641674177372737210241593443057121 : Int) * 1566311272210705452581051789294219626562500 := rfl
  have hBridge26 : ((q11EdgeS001G005082P03U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P03AtanArgument_exact : q11EdgeS001G005082P03U / q11EdgeS001G005082Y = q11EdgeS001G005082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P03U = N3.frac (2225568920500718500239) (1251523580365430211250) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (1251523580365430211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99936278412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2225568920500718500239 : Int) * 1001218864292344169 * (99936278412500000000 : Int) = (2225568920500718500239 : Int) * 1251523580365430211250 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P03U / q11EdgeS001G005082Y) = N3.frac (2225568920500718500239) (99936278412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P03AtanArgument = N3.frac (2225568920500718500239) (99936278412500000000) := rfl
  have hInt10 : (99936278412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (99936278412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2225568920500718500239 : Int) * 99936278412500000000 = (2225568920500718500239 : Int) * 99936278412500000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P03U / q11EdgeS001G005082Y) = q11EdgeS001G005082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P03LogK : Int := 2
def q11EdgeS001G005082P03LogDown : Rat := ((54437563579 : Rat) / 68719476736)
def q11EdgeS001G005082P03LogUp : Rat := ((871001017265 : Rat) / 1099511627776)
def q11EdgeS001G005082P03LogY : Rat := ((-14281913157 : Rat) / 123157040315)
theorem q11EdgeS001G005082P03LogK_exact : logRed q11EdgeS001G005082P03LogArgument = q11EdgeS001G005082P03LogK := by
  have hBridge1 : q11EdgeS001G005082P03LogArgument = N3.frac (4963144279641674177372737210241593443057121) (1566311272210705452581051789294219626562500) := rfl
  have hInt2 : (1566311272210705452581051789294219626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-46793674466835142762421000672548239830719 : Int) * 4963144279641674177372737210241593443057121 + (148274332103667128787128963583180423702968 : Int) * 1566311272210705452581051789294219626562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P03LogArgument.num = (4963144279641674177372737210241593443057121 : Int) ∧ q11EdgeS001G005082P03LogArgument.den = (1566311272210705452581051789294219626562500 : Nat) := N3.canonical hInt2 (-46793674466835142762421000672548239830719) (148274332103667128787128963583180423702968) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4963144279641674177372737210241593443057121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4963144279641674177372737210241593443057121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4963144279641674177372737210241593443057121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566311272210705452581051789294219626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566311272210705452581051789294219626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566311272210705452581051789294219626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566311272210705452581051789294219626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3132622544421410905162103578588439253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4963144279641674177372737210241593443057121 : Int) * 1 * (3132622544421410905162103578588439253125000 : Int) = (4963144279641674177372737210241593443057121 : Int) * 1566311272210705452581051789294219626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P03LogArgument / pow2z (1 : Int)) = N3.frac (4963144279641674177372737210241593443057121) (3132622544421410905162103578588439253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3132622544421410905162103578588439253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132622544421410905162103578588439253124999 rfl
  have hInt41 : (4 : Int) * 3132622544421410905162103578588439253125000 < (4963144279641674177372737210241593443057121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358942661239378911469797316371023316671362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G005082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4963144279641674177372737210241593443057121 : Int) - (Nat.log2 1566311272210705452581051789294219626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G005082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G005082P03LogDown_exact : rdn (q11EdgeS001G005082P03LogArgument / pow2z q11EdgeS001G005082P03LogK) = q11EdgeS001G005082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogArgument = N3.frac (4963144279641674177372737210241593443057121) (1566311272210705452581051789294219626562500) := rfl
  have hInt10 : (1566311272210705452581051789294219626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4963144279641674177372737210241593443057121 : Int) * 1 * (6265245088842821810324207157176878506250000 : Int) = (4963144279641674177372737210241593443057121 : Int) * 1566311272210705452581051789294219626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P03LogArgument / pow2z q11EdgeS001G005082P03LogK) = N3.frac (4963144279641674177372737210241593443057121) (6265245088842821810324207157176878506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6265245088842821810324207157176878506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871001017264 : Int) * 6265245088842821810324207157176878506250000 ≤ (4963144279641674177372737210241593443057121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5582259372253545572088827471856694558192896 rfl
  have hInt18 : (4963144279641674177372737210241593443057121 : Int) * 1099511627776 < ((871001017264 : Int)+1) * 6265245088842821810324207157176878506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682985716589276238235379685320183948057103 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P03LogArgument / pow2z q11EdgeS001G005082P03LogK)) = N3.frac (871001017264) 1099511627776 := root129_rdn_cert (871001017264 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P03LogDown = N3.frac (54437563579) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871001017264 : Int) * 68719476736 = (54437563579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P03LogArgument / pow2z q11EdgeS001G005082P03LogK)) = q11EdgeS001G005082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P03LogUp_exact : rup (q11EdgeS001G005082P03LogArgument / pow2z q11EdgeS001G005082P03LogK) = q11EdgeS001G005082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogArgument = N3.frac (4963144279641674177372737210241593443057121) (1566311272210705452581051789294219626562500) := rfl
  have hInt10 : (1566311272210705452581051789294219626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4963144279641674177372737210241593443057121 : Int) * 1 * (6265245088842821810324207157176878506250000 : Int) = (4963144279641674177372737210241593443057121 : Int) * 1566311272210705452581051789294219626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P03LogArgument / pow2z q11EdgeS001G005082P03LogK) = N3.frac (4963144279641674177372737210241593443057121) (6265245088842821810324207157176878506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6265245088842821810324207157176878506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871001017265 : Int)-1) * 6265245088842821810324207157176878506250000 < (4963144279641674177372737210241593443057121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5582259372253545572088827471856694558192895 rfl
  have hInt18 : (4963144279641674177372737210241593443057121 : Int) * 1099511627776 ≤ (871001017265 : Int) * 6265245088842821810324207157176878506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 682985716589276238235379685320183948057104 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P03LogArgument / pow2z q11EdgeS001G005082P03LogK)) = N3.frac (871001017265) 1099511627776 := root129_rup_cert (871001017265 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P03LogUp = N3.frac (871001017265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871001017265 : Int) * 1099511627776 = (871001017265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P03LogArgument / pow2z q11EdgeS001G005082P03LogK)) = q11EdgeS001G005082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P03LogY_exact : logCoordinate q11EdgeS001G005082P03LogDown = q11EdgeS001G005082P03LogY := by
  have hBridge1 : q11EdgeS001G005082P03LogDown = N3.frac (54437563579) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((54437563579 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-14281913157 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P03LogDown - (1 : Rat)) = N3.frac (-14281913157) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((54437563579 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (123157040315 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P03LogDown + (1 : Rat)) = N3.frac (123157040315) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14281913157 : Int) * 68719476736 * (123157040315 : Int) = (-14281913157 : Int) * 68719476736 * (123157040315 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P03LogDown - (1 : Rat)) / (q11EdgeS001G005082P03LogDown + (1 : Rat))) = N3.frac (-14281913157) (123157040315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P03LogDown = ((q11EdgeS001G005082P03LogDown - (1 : Rat)) / (q11EdgeS001G005082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P03LogDown = N3.frac (-14281913157) (123157040315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt23 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14281913157 : Int) * 123157040315 = (-14281913157 : Int) * 123157040315 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P03LogDown = q11EdgeS001G005082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P03LogH0 : Rat := ((62092819577459936702114495627826525930828744430685514378318859636418457866251275367906977997269026184762524916668 : Rat) / 61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125)
def q11EdgeS001G005082P03LogH1 : Rat := ((4108549858515588891665370591624461843581114410900028327080245671237215905421839959053299021 : Rat) / 12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375)
def q11EdgeS001G005082P03LogH2 : Rat := ((54258981953759136588928639900673330181102394455403464556732569753568 : Rat) / 268686710316935836853589090290742107423280096191222444288828095203125)
def q11EdgeS001G005082P03LogH3 : Rat := ((2557396220673159272327375423896273143476673607 : Rat) / 17714451069934735938694662834572432541991248125)
def q11EdgeS001G005082P03LogH4 : Rat := ((168679979761472695651316 : Rat) / 1501598001335902994623275)
def q11EdgeS001G005082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P03LogP1 : Rat := ((203973043424089706649 : Rat) / 15167656579150535299225)
def q11EdgeS001G005082P03LogP2 : Rat := ((41605002443685585120199805099634874809201 : Rat) / 230057806103048518684346270578862760285600625)
def q11EdgeS001G005082P03LogP3 : Rat := ((8486298970105238213676222950194898352727900643486891936077449 : Rat) / 3489437796323842037059598575204442953549092158327564211543222015625)
def q11EdgeS001G005082P03LogP4 : Rat := ((1730976228339083509451064706593905030896073025038428191627853089855156006154258401 : Rat) / 52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625)
def q11EdgeS001G005082P03LogP5 : Rat := ((353072489389074900146567293818476424845007472191384280977949362034216374469352162010374126922233808249 : Rat) / 802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625)
def q11EdgeS001G005082P03LogP6 : Rat := ((72017270210009226788661416553076416739212435529256044347296532179196119803608790873184899664849739807216660683108526347601 : Rat) / 12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625)
theorem q11EdgeS001G005082P03LogH6_exact : hsum (q11EdgeS001G005082P03LogY ^ 2) 6 0 = q11EdgeS001G005082P03LogH6 := by
  have hBridge1 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt2 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge6 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge8 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P03LogH5_exact : hsum (q11EdgeS001G005082P03LogY ^ 2) 5 1 = q11EdgeS001G005082P03LogH5 := by
  have hBridge1 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt2 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge6 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge8 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (203973043424089706649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15167656579150535299225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH6)) = q11EdgeS001G005082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 5 0 q11EdgeS001G005082P03LogH6 q11EdgeS001G005082P03LogH5 q11EdgeS001G005082P03LogH6_exact hBridge32
theorem q11EdgeS001G005082P03LogH4_exact : hsum (q11EdgeS001G005082P03LogY ^ 2) 4 2 = q11EdgeS001G005082P03LogH4 := by
  have hBridge1 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt2 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge6 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge8 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogH4 = N3.frac (168679979761472695651316) (1501598001335902994623275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166844222370655888291475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (203973043424089706649 : Int) * (1 : Int) * (166844222370655888291475 : Int) = (203973043424089706649 : Int) * 15167656579150535299225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH5) = N3.frac (203973043424089706649) (166844222370655888291475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166844222370655888291475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1501598001335902994623275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166844222370655888291475 + (203973043424089706649 : Int) * 9) * (1501598001335902994623275 : Int) = (168679979761472695651316 : Int) * 9 * 166844222370655888291475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH5)) = N3.frac (168679979761472695651316) (1501598001335902994623275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1501598001335902994623275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1501598001335902994623275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168679979761472695651316 : Int) * 1501598001335902994623275 = (168679979761472695651316 : Int) * 1501598001335902994623275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH5)) = q11EdgeS001G005082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 4 1 q11EdgeS001G005082P03LogH5 q11EdgeS001G005082P03LogH4 q11EdgeS001G005082P03LogH5_exact hBridge32
theorem q11EdgeS001G005082P03LogH3_exact : hsum (q11EdgeS001G005082P03LogY ^ 2) 3 3 = q11EdgeS001G005082P03LogH3 := by
  have hBridge1 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt2 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge6 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge8 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogH3 = N3.frac (2557396220673159272327375423896273143476673607) (17714451069934735938694662834572432541991248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P03LogH4 = N3.frac (168679979761472695651316) (1501598001335902994623275) := rfl
  have hInt19 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1501598001335902994623275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2530635867133533705527808976367490363141606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (203973043424089706649 : Int) * (168679979761472695651316 : Int) * (2530635867133533705527808976367490363141606875 : Int) = (3822907648517938114223778218397540047866676 : Int) * 15167656579150535299225 * 1501598001335902994623275 := rfl
  have hBridge23 : ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH4) = N3.frac (3822907648517938114223778218397540047866676) (2530635867133533705527808976367490363141606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2530635867133533705527808976367490363141606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17714451069934735938694662834572432541991248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2530635867133533705527808976367490363141606875 + (3822907648517938114223778218397540047866676 : Int) * 7) * (17714451069934735938694662834572432541991248125 : Int) = (2557396220673159272327375423896273143476673607 : Int) * 7 * 2530635867133533705527808976367490363141606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH4)) = N3.frac (2557396220673159272327375423896273143476673607) (17714451069934735938694662834572432541991248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17714451069934735938694662834572432541991248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17714451069934735938694662834572432541991248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2557396220673159272327375423896273143476673607 : Int) * 17714451069934735938694662834572432541991248125 = (2557396220673159272327375423896273143476673607 : Int) * 17714451069934735938694662834572432541991248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH4)) = q11EdgeS001G005082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 3 2 q11EdgeS001G005082P03LogH4 q11EdgeS001G005082P03LogH3 q11EdgeS001G005082P03LogH4_exact hBridge32
theorem q11EdgeS001G005082P03LogH2_exact : hsum (q11EdgeS001G005082P03LogY ^ 2) 2 4 = q11EdgeS001G005082P03LogH2 := by
  have hBridge1 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt2 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge6 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge8 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogH2 = N3.frac (54258981953759136588928639900673330181102394455403464556732569753568) (268686710316935836853589090290742107423280096191222444288828095203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P03LogH3 = N3.frac (2557396220673159272327375423896273143476673607) (17714451069934735938694662834572432541991248125) := rfl
  have hInt19 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17714451069934735938694662834572432541991248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268686710316935836853589090290742107423280096191222444288828095203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (203973043424089706649 : Int) * (2557396220673159272327375423896273143476673607 : Int) * (268686710316935836853589090290742107423280096191222444288828095203125 : Int) = (521639890371969218210821842524908696446375217158975698966950712943 : Int) * 15167656579150535299225 * 17714451069934735938694662834572432541991248125 := rfl
  have hBridge23 : ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH3) = N3.frac (521639890371969218210821842524908696446375217158975698966950712943) (268686710316935836853589090290742107423280096191222444288828095203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268686710316935836853589090290742107423280096191222444288828095203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (268686710316935836853589090290742107423280096191222444288828095203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 268686710316935836853589090290742107423280096191222444288828095203125 + (521639890371969218210821842524908696446375217158975698966950712943 : Int) * 5) * (268686710316935836853589090290742107423280096191222444288828095203125 : Int) = (54258981953759136588928639900673330181102394455403464556732569753568 : Int) * 5 * 268686710316935836853589090290742107423280096191222444288828095203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH3)) = N3.frac (54258981953759136588928639900673330181102394455403464556732569753568) (268686710316935836853589090290742107423280096191222444288828095203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (268686710316935836853589090290742107423280096191222444288828095203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (268686710316935836853589090290742107423280096191222444288828095203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54258981953759136588928639900673330181102394455403464556732569753568 : Int) * 268686710316935836853589090290742107423280096191222444288828095203125 = (54258981953759136588928639900673330181102394455403464556732569753568 : Int) * 268686710316935836853589090290742107423280096191222444288828095203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH3)) = q11EdgeS001G005082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 2 3 q11EdgeS001G005082P03LogH3 q11EdgeS001G005082P03LogH2 q11EdgeS001G005082P03LogH3_exact hBridge32
theorem q11EdgeS001G005082P03LogH1_exact : hsum (q11EdgeS001G005082P03LogY ^ 2) 1 5 = q11EdgeS001G005082P03LogH1 := by
  have hBridge1 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt2 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge6 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge8 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogH1 = N3.frac (4108549858515588891665370591624461843581114410900028327080245671237215905421839959053299021) (12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P03LogH2 = N3.frac (54258981953759136588928639900673330181102394455403464556732569753568) (268686710316935836853589090290742107423280096191222444288828095203125) := rfl
  have hInt19 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (268686710316935836853589090290742107423280096191222444288828095203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4075347749468985855308552055896880364673151494142818512181036887877271877245364209030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (203973043424089706649 : Int) * (54258981953759136588928639900673330181102394455403464556732569753568 : Int) * (4075347749468985855308552055896880364673151494142818512181036887877271877245364209030078125 : Int) = (11067369682201012118939511909193826302654305585736604966402927786648009392158583341073632 : Int) * 15167656579150535299225 * 268686710316935836853589090290742107423280096191222444288828095203125 := rfl
  have hBridge23 : ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH2) = N3.frac (11067369682201012118939511909193826302654305585736604966402927786648009392158583341073632) (4075347749468985855308552055896880364673151494142818512181036887877271877245364209030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4075347749468985855308552055896880364673151494142818512181036887877271877245364209030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4075347749468985855308552055896880364673151494142818512181036887877271877245364209030078125 + (11067369682201012118939511909193826302654305585736604966402927786648009392158583341073632 : Int) * 3) * (12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375 : Int) = (4108549858515588891665370591624461843581114410900028327080245671237215905421839959053299021 : Int) * 3 * 4075347749468985855308552055896880364673151494142818512181036887877271877245364209030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH2)) = N3.frac (4108549858515588891665370591624461843581114410900028327080245671237215905421839959053299021) (12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4108549858515588891665370591624461843581114410900028327080245671237215905421839959053299021 : Int) * 12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375 = (4108549858515588891665370591624461843581114410900028327080245671237215905421839959053299021 : Int) * 12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH2)) = q11EdgeS001G005082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 1 4 q11EdgeS001G005082P03LogH2 q11EdgeS001G005082P03LogH1 q11EdgeS001G005082P03LogH2_exact hBridge32
theorem q11EdgeS001G005082P03LogH0_exact : hsum (q11EdgeS001G005082P03LogY ^ 2) 0 6 = q11EdgeS001G005082P03LogH0 := by
  have hBridge1 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt2 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge6 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge8 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P03LogH0 = N3.frac (62092819577459936702114495627826525930828744430685514378318859636418457866251275367906977997269026184762524916668) (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P03LogH1 = N3.frac (4108549858515588891665370591624461843581114410900028327080245671237215905421839959053299021) (12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375) := rfl
  have hInt19 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (203973043424089706649 : Int) * (4108549858515588891665370591624461843581114410900028327080245671237215905421839959053299021 : Int) * (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 : Int) = (279344472900345944473549841652067283582173174446413226938618825349028037491578628442973945778343552190522963543 : Int) * 15167656579150535299225 * 12226043248406957565925656167690641094019454482428455536543110663631815631736092627090234375 := rfl
  have hBridge23 : ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH1) = N3.frac (279344472900345944473549841652067283582173174446413226938618825349028037491578628442973945778343552190522963543) (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 + (279344472900345944473549841652067283582173174446413226938618825349028037491578628442973945778343552190522963543 : Int) * 1) * (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 : Int) = (62092819577459936702114495627826525930828744430685514378318859636418457866251275367906977997269026184762524916668 : Int) * 1 * 61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH1)) = N3.frac (62092819577459936702114495627826525930828744430685514378318859636418457866251275367906977997269026184762524916668) (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62092819577459936702114495627826525930828744430685514378318859636418457866251275367906977997269026184762524916668 : Int) * 61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 = (62092819577459936702114495627826525930828744430685514378318859636418457866251275367906977997269026184762524916668 : Int) * 61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P03LogY ^ 2) * q11EdgeS001G005082P03LogH1)) = q11EdgeS001G005082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 0 5 q11EdgeS001G005082P03LogH1 q11EdgeS001G005082P03LogH0 q11EdgeS001G005082P03LogH1_exact hBridge32
theorem q11EdgeS001G005082P03LogP0_exact : (q11EdgeS001G005082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P03LogP0 := by
  have hBridge1 : q11EdgeS001G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P03LogP1_exact : (q11EdgeS001G005082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P03LogP1 := by
  have hBridge1 : q11EdgeS001G005082P03LogP1 = N3.frac (203973043424089706649) (15167656579150535299225) := rfl
  have hBridge2 : q11EdgeS001G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt4 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge8 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge10 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (203973043424089706649 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 1 * 15167656579150535299225 := rfl
  have hBridge15 : (q11EdgeS001G005082P03LogP0 * (q11EdgeS001G005082P03LogY ^ 2)) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203973043424089706649 : Int) * 15167656579150535299225 = (203973043424089706649 : Int) * 15167656579150535299225 := rfl
  have hBridge19 : (q11EdgeS001G005082P03LogP0 * (q11EdgeS001G005082P03LogY ^ 2)) = q11EdgeS001G005082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 0 q11EdgeS001G005082P03LogP0 q11EdgeS001G005082P03LogP1 q11EdgeS001G005082P03LogP0_exact hBridge19
theorem q11EdgeS001G005082P03LogP2_exact : (q11EdgeS001G005082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P03LogP2 := by
  have hBridge1 : q11EdgeS001G005082P03LogP2 = N3.frac (41605002443685585120199805099634874809201) (230057806103048518684346270578862760285600625) := rfl
  have hBridge2 : q11EdgeS001G005082P03LogP1 = N3.frac (203973043424089706649) (15167656579150535299225) := rfl
  have hBridge3 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt4 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge8 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge10 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge9.trans hBridge8
  have hInt11 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230057806103048518684346270578862760285600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203973043424089706649 : Int) * (203973043424089706649 : Int) * (230057806103048518684346270578862760285600625 : Int) = (41605002443685585120199805099634874809201 : Int) * 15167656579150535299225 * 15167656579150535299225 := rfl
  have hBridge15 : (q11EdgeS001G005082P03LogP1 * (q11EdgeS001G005082P03LogY ^ 2)) = N3.frac (41605002443685585120199805099634874809201) (230057806103048518684346270578862760285600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230057806103048518684346270578862760285600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230057806103048518684346270578862760285600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41605002443685585120199805099634874809201 : Int) * 230057806103048518684346270578862760285600625 = (41605002443685585120199805099634874809201 : Int) * 230057806103048518684346270578862760285600625 := rfl
  have hBridge19 : (q11EdgeS001G005082P03LogP1 * (q11EdgeS001G005082P03LogY ^ 2)) = q11EdgeS001G005082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 1 q11EdgeS001G005082P03LogP1 q11EdgeS001G005082P03LogP2 q11EdgeS001G005082P03LogP1_exact hBridge19
theorem q11EdgeS001G005082P03LogP3_exact : (q11EdgeS001G005082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P03LogP3 := by
  have hBridge1 : q11EdgeS001G005082P03LogP3 = N3.frac (8486298970105238213676222950194898352727900643486891936077449) (3489437796323842037059598575204442953549092158327564211543222015625) := rfl
  have hBridge2 : q11EdgeS001G005082P03LogP2 = N3.frac (41605002443685585120199805099634874809201) (230057806103048518684346270578862760285600625) := rfl
  have hBridge3 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt4 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge8 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge10 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge9.trans hBridge8
  have hInt11 : (230057806103048518684346270578862760285600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3489437796323842037059598575204442953549092158327564211543222015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41605002443685585120199805099634874809201 : Int) * (203973043424089706649 : Int) * (3489437796323842037059598575204442953549092158327564211543222015625 : Int) = (8486298970105238213676222950194898352727900643486891936077449 : Int) * 230057806103048518684346270578862760285600625 * 15167656579150535299225 := rfl
  have hBridge15 : (q11EdgeS001G005082P03LogP2 * (q11EdgeS001G005082P03LogY ^ 2)) = N3.frac (8486298970105238213676222950194898352727900643486891936077449) (3489437796323842037059598575204442953549092158327564211543222015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3489437796323842037059598575204442953549092158327564211543222015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3489437796323842037059598575204442953549092158327564211543222015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8486298970105238213676222950194898352727900643486891936077449 : Int) * 3489437796323842037059598575204442953549092158327564211543222015625 = (8486298970105238213676222950194898352727900643486891936077449 : Int) * 3489437796323842037059598575204442953549092158327564211543222015625 := rfl
  have hBridge19 : (q11EdgeS001G005082P03LogP2 * (q11EdgeS001G005082P03LogY ^ 2)) = q11EdgeS001G005082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 2 q11EdgeS001G005082P03LogP2 q11EdgeS001G005082P03LogP3 q11EdgeS001G005082P03LogP2_exact hBridge19
theorem q11EdgeS001G005082P03LogP4_exact : (q11EdgeS001G005082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P03LogP4 := by
  have hBridge1 : q11EdgeS001G005082P03LogP4 = N3.frac (1730976228339083509451064706593905030896073025038428191627853089855156006154258401) (52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625) := rfl
  have hBridge2 : q11EdgeS001G005082P03LogP3 = N3.frac (8486298970105238213676222950194898352727900643486891936077449) (3489437796323842037059598575204442953549092158327564211543222015625) := rfl
  have hBridge3 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt4 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge8 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge10 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge9.trans hBridge8
  have hInt11 : (3489437796323842037059598575204442953549092158327564211543222015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8486298970105238213676222950194898352727900643486891936077449 : Int) * (203973043424089706649 : Int) * (52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625 : Int) = (1730976228339083509451064706593905030896073025038428191627853089855156006154258401 : Int) * 3489437796323842037059598575204442953549092158327564211543222015625 * 15167656579150535299225 := rfl
  have hBridge15 : (q11EdgeS001G005082P03LogP3 * (q11EdgeS001G005082P03LogY ^ 2)) = N3.frac (1730976228339083509451064706593905030896073025038428191627853089855156006154258401) (52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1730976228339083509451064706593905030896073025038428191627853089855156006154258401 : Int) * 52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625 = (1730976228339083509451064706593905030896073025038428191627853089855156006154258401 : Int) * 52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625 := rfl
  have hBridge19 : (q11EdgeS001G005082P03LogP3 * (q11EdgeS001G005082P03LogY ^ 2)) = q11EdgeS001G005082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 3 q11EdgeS001G005082P03LogP3 q11EdgeS001G005082P03LogP4 q11EdgeS001G005082P03LogP3_exact hBridge19
theorem q11EdgeS001G005082P03LogP5_exact : (q11EdgeS001G005082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P03LogP5 := by
  have hBridge1 : q11EdgeS001G005082P03LogP5 = N3.frac (353072489389074900146567293818476424845007472191384280977949362034216374469352162010374126922233808249) (802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625) := rfl
  have hBridge2 : q11EdgeS001G005082P03LogP4 = N3.frac (1730976228339083509451064706593905030896073025038428191627853089855156006154258401) (52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625) := rfl
  have hBridge3 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt4 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge8 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge10 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge9.trans hBridge8
  have hInt11 : (52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1730976228339083509451064706593905030896073025038428191627853089855156006154258401 : Int) * (203973043424089706649 : Int) * (802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625 : Int) = (353072489389074900146567293818476424845007472191384280977949362034216374469352162010374126922233808249 : Int) * 52926594148947868250760416310349095645105863560296344314039440102302232172017717000390625 * 15167656579150535299225 := rfl
  have hBridge15 : (q11EdgeS001G005082P03LogP4 * (q11EdgeS001G005082P03LogY ^ 2)) = N3.frac (353072489389074900146567293818476424845007472191384280977949362034216374469352162010374126922233808249) (802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353072489389074900146567293818476424845007472191384280977949362034216374469352162010374126922233808249 : Int) * 802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625 = (353072489389074900146567293818476424845007472191384280977949362034216374469352162010374126922233808249 : Int) * 802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625 := rfl
  have hBridge19 : (q11EdgeS001G005082P03LogP4 * (q11EdgeS001G005082P03LogY ^ 2)) = q11EdgeS001G005082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 4 q11EdgeS001G005082P03LogP4 q11EdgeS001G005082P03LogP5 q11EdgeS001G005082P03LogP4_exact hBridge19
theorem q11EdgeS001G005082P03LogP6_exact : (q11EdgeS001G005082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P03LogP6 := by
  have hBridge1 : q11EdgeS001G005082P03LogP6 = N3.frac (72017270210009226788661416553076416739212435529256044347296532179196119803608790873184899664849739807216660683108526347601) (12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625) := rfl
  have hBridge2 : q11EdgeS001G005082P03LogP5 = N3.frac (353072489389074900146567293818476424845007472191384280977949362034216374469352162010374126922233808249) (802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625) := rfl
  have hBridge3 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hInt4 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge8 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge10 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge9.trans hBridge8
  have hInt11 : (802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (353072489389074900146567293818476424845007472191384280977949362034216374469352162010374126922233808249 : Int) * (203973043424089706649 : Int) * (12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625 : Int) = (72017270210009226788661416553076416739212435529256044347296532179196119803608790873184899664849739807216660683108526347601 : Int) * 802772403955319360488843451768499462951254172158949365602340789754148439334541516096935117551827047176259765625 * 15167656579150535299225 := rfl
  have hBridge15 : (q11EdgeS001G005082P03LogP5 * (q11EdgeS001G005082P03LogY ^ 2)) = N3.frac (72017270210009226788661416553076416739212435529256044347296532179196119803608790873184899664849739807216660683108526347601) (12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72017270210009226788661416553076416739212435529256044347296532179196119803608790873184899664849739807216660683108526347601 : Int) * 12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625 = (72017270210009226788661416553076416739212435529256044347296532179196119803608790873184899664849739807216660683108526347601 : Int) * 12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625 := rfl
  have hBridge19 : (q11EdgeS001G005082P03LogP5 * (q11EdgeS001G005082P03LogY ^ 2)) = q11EdgeS001G005082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03LogY ^ 2) 5 q11EdgeS001G005082P03LogP5 q11EdgeS001G005082P03LogP6 q11EdgeS001G005082P03LogP5_exact hBridge19
def q11EdgeS001G005082P03LogPositive : QI := ⟨((1268084484931 : Rat) / 1099511627776), ((158510560617 : Rat) / 137438953472)⟩
theorem q11EdgeS001G005082P03LogPositive_exact : logPos q11EdgeS001G005082P03LogArgument q11EdgeS001G005082P03LogK = q11EdgeS001G005082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P03LogArgument q11EdgeS001G005082P03LogK q11EdgeS001G005082P03LogDown q11EdgeS001G005082P03LogUp q11EdgeS001G005082P03LogY q11EdgeS001G005082P03LogH0 q11EdgeS001G005082P03LogP6 q11EdgeS001G005082P03LogPositive
    q11EdgeS001G005082P03LogDown_exact q11EdgeS001G005082P03LogUp_exact q11EdgeS001G005082P03LogY_exact q11EdgeS001G005082P03LogH0_exact q11EdgeS001G005082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P03LogDown = N3.frac (54437563579) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G005082P03LogUp = N3.frac (871001017265) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P03LogY = N3.frac (-14281913157) (123157040315) := rfl
  have hBridge7 : q11EdgeS001G005082P03LogH0 = N3.frac (62092819577459936702114495627826525930828744430685514378318859636418457866251275367906977997269026184762524916668) (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125) := rfl
  have hBridge8 : q11EdgeS001G005082P03LogP6 = N3.frac (72017270210009226788661416553076416739212435529256044347296532179196119803608790873184899664849739807216660683108526347601) (12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (54437563579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54437563578 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (123157040315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123157040314 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14281913157 : Int) * 1 < (0 : Int) * 123157040315 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14281913156 rfl
  have hBridge16 : q11EdgeS001G005082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082P03LogY) = N3.frac (14281913157) (123157040315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14281913157) (123157040315))
  have hInt18 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14281913157 : Int) * (62092819577459936702114495627826525930828744430685514378318859636418457866251275367906977997269026184762524916668 : Int) * (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 : Int) = (-886804256878552250626316204827474636005104716998397922329024796982601009757664235944940684611306015136737417527901037800876 : Int) * 123157040315 * 61813475104559590757640945786174458647246571256239101151380240811069429828759696739464004051490682632572001953125 := rfl
  have hBridge22 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0) = N3.frac (-886804256878552250626316204827474636005104716998397922329024796982601009757664235944940684611306015136737417527901037800876) (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-886804256878552250626316204827474636005104716998397922329024796982601009757664235944940684611306015136737417527901037800876 : Int) * (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 : Int) = (-1773608513757104501252632409654949272010209433996795844658049593965202019515328471889881369222612030273474835055802075601752 : Int) * 1 * 7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) = N3.frac (-1773608513757104501252632409654949272010209433996795844658049593965202019515328471889881369222612030273474835055802075601752) (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1499581815068490842464865148597509800765635128313231786633906030881093344696448095599002115184523356913430909265446280252941255775688358154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14281913157 : Int) * (72017270210009226788661416553076416739212435529256044347296532179196119803608790873184899664849739807216660683108526347601 : Int) * (1499581815068490842464865148597509800765635128313231786633906030881093344696448095599002115184523356913430909265446280252941255775688358154296875 : Int) = (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357 : Int) * 123157040315 * 12176176134413390904203665610779173755476710022732505827301197684527137661561204558076604304474945167599214640687155752009687744140625 := rfl
  have hBridge32 : ((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) = N3.frac (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357) (1499581815068490842464865148597509800765635128313231786633906030881093344696448095599002115184523356913430909265446280252941255775688358154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (123157040315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14281913157 : Int) * (-14281913157 : Int) * (15167656579150535299225 : Int) = (203973043424089706649 : Int) * 123157040315 * 123157040315 := rfl
  have hBridge37 : (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) = N3.frac (203973043424089706649) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082P03LogY ^ 2) = (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogY) := pow_two q11EdgeS001G005082P03LogY
  have hBridge39 : (q11EdgeS001G005082P03LogY ^ 2) = N3.frac (203973043424089706649) (15167656579150535299225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15167656579150535299225 - (203973043424089706649 : Int) * 1) * (15167656579150535299225 : Int) = (14963683535726445592576 : Int) * 1 * 15167656579150535299225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2)) = N3.frac (14963683535726445592576) (15167656579150535299225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1499581815068490842464865148597509800765635128313231786633906030881093344696448095599002115184523356913430909265446280252941255775688358154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15167656579150535299225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1479415597229448034125769078394532228652679048387448406141159863615792395780038477659512365832434586021078964482770769053732626130534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14963683535726445592576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357 : Int) * 15167656579150535299225 * (1479415597229448034125769078394532228652679048387448406141159863615792395780038477659512365832434586021078964482770769053732626130534400000000000 : Int) = (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357 : Int) * 1499581815068490842464865148597509800765635128313231786633906030881093344696448095599002115184523356913430909265446280252941255775688358154296875 * (14963683535726445592576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))) = N3.frac (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357) (1479415597229448034125769078394532228652679048387448406141159863615792395780038477659512365832434586021078964482770769053732626130534400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1479415597229448034125769078394532228652679048387448406141159863615792395780038477659512365832434586021078964482770769053732626130534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357 : Int) * (739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000 : Int) = (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357 : Int) * 1 * 1479415597229448034125769078394532228652679048387448406141159863615792395780038477659512365832434586021078964482770769053732626130534400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2)))) = N3.frac (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357) (739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G005082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G005082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G005082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871001017265 : Int) * 68719476736 - (54437563579 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G005082P03LogUp - q11EdgeS001G005082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871001017264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (54437563579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (871001017264 : Int) = (1 : Int) * 1099511627776 * (54437563579 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082P03LogUp - q11EdgeS001G005082P03LogDown) / q11EdgeS001G005082P03LogDown) = N3.frac (1) (871001017264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1627357156952392837538345986233985451517946953226193246755275849977371635358042325425463602415678044623186860931047845959105888743587840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1773608513757104501252632409654949272010209433996795844658049593965202019515328471889881369222612030273474835055802075601752 : Int) * 739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000 - (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357 : Int) * 7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375) * (1627357156952392837538345986233985451517946953226193246755275849977371635358042325425463602415678044623186860931047845959105888743587840000000000 : Int) = (-379138807375569021998283262148498278726402802505922032672449284860699947086779129872458503105295505161143135847379102861864146085523125721798459 : Int) * 7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 * 739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) = N3.frac (-379138807375569021998283262148498278726402802505922032672449284860699947086779129872458503105295505161143135847379102861864146085523125721798459) (1627357156952392837538345986233985451517946953226193246755275849977371635358042325425463602415678044623186860931047845959105888743587840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1627357156952392837538345986233985451517946953226193246755275849977371635358042325425463602415678044623186860931047845959105888743587840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-379138807375569021998283262148498278726402802505922032672449284860699947086779129872458503105295505161143135847379102861864146085523125721798459 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1627357156952392837538345986233985451517946953226193246755275849977371635358042325425463602415678044623186860931047845959105888743587840000000000) * (79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 : Int) = (91643420060333494665472467900595747302898364743814452523444547563182324844706327740432758998453524888986609247275618892318467174692674952987015717140497 : Int) * 1627357156952392837538345986233985451517946953226193246755275849977371635358042325425463602415678044623186860931047845959105888743587840000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) + ((q11EdgeS001G005082P03LogK : Rat) * L2.lo)) = N3.frac (91643420060333494665472467900595747302898364743814452523444547563182324844706327740432758998453524888986609247275618892318467174692674952987015717140497) (79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1162397969251709169670247133024275322512819252304423747682339892840979739541458803875331144582627174730847757807891318542218491959705600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1773608513757104501252632409654949272010209433996795844658049593965202019515328471889881369222612030273474835055802075601752 : Int) * 739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000 + (1028544398943554929164380343487639665054173120803296158185429820310534945106508646452600937017142389380714269759692270102683877286357 : Int) * 7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375) * (1162397969251709169670247133024275322512819252304423747682339892840979739541458803875331144582627174730847757807891318542218491959705600000000000 : Int) = (-270813433836459590459236871757267860867897991414059764957796272689060039912437697224278475043502900741619792381502828624943928640765226186956063 : Int) * 7612764645462494359258687354482617173242246339950159175779899235463286067684621517789342398460761336826540376681274365234375 * 739707798614724017062884539197266114326339524193724203070579931807896197890019238829756182916217293010539482241385384526866313065267200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) = N3.frac (-270813433836459590459236871757267860867897991414059764957796272689060039912437697224278475043502900741619792381502828624943928640765226186956063) (1162397969251709169670247133024275322512819252304423747682339892840979739541458803875331144582627174730847757807891318542218491959705600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1162397969251709169670247133024275322512819252304423747682339892840979739541458803875331144582627174730847757807891318542218491959705600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871001017264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8136785784761964187691729931169927257589734766130966233776379249886858176790211627127318012078390223115934304655239229795529443717939200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-270813433836459590459236871757267860867897991414059764957796272689060039912437697224278475043502900741619792381502828624943928640765226186956063 : Int) * 871001017264 + (1 : Int) * 1162397969251709169670247133024275322512819252304423747682339892840979739541458803875331144582627174730847757807891318542218491959705600000000000) * (8136785784761964187691729931169927257589734766130966233776379249886858176790211627127318012078390223115934304655239229795529443717939200000000000 : Int) = (-1895694036845875254590541974281560586934888339967114522042956299700571998669780961407264213344222274385985640761682305705273330652703783308692441 : Int) * 1162397969251709169670247133024275322512819252304423747682339892840979739541458803875331144582627174730847757807891318542218491959705600000000000 * 871001017264 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) + ((q11EdgeS001G005082P03LogUp - q11EdgeS001G005082P03LogDown) / q11EdgeS001G005082P03LogDown)) = N3.frac (-1895694036845875254590541974281560586934888339967114522042956299700571998669780961407264213344222274385985640761682305705273330652703783308692441) (8136785784761964187691729931169927257589734766130966233776379249886858176790211627127318012078390223115934304655239229795529443717939200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8136785784761964187691729931169927257589734766130966233776379249886858176790211627127318012078390223115934304655239229795529443717939200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1895694036845875254590541974281560586934888339967114522042956299700571998669780961407264213344222274385985640761682305705273330652703783308692441 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8136785784761964187691729931169927257589734766130966233776379249886858176790211627127318012078390223115934304655239229795529443717939200000000000) * (79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 : Int) = (91643420060645700284780552939955656825090836740150736662453039693408786458296830147217934960717545149474740834183528941637600655007346083454700413306863 : Int) * 8136785784761964187691729931169927257589734766130966233776379249886858176790211627127318012078390223115934304655239229795529443717939200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) + ((q11EdgeS001G005082P03LogUp - q11EdgeS001G005082P03LogDown) / q11EdgeS001G005082P03LogDown)) + ((q11EdgeS001G005082P03LogK : Rat) * L2.hi)) = N3.frac (91643420060645700284780552939955656825090836740150736662453039693408786458296830147217934960717545149474740834183528941637600655007346083454700413306863) (79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268084484931 : Int) * 79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 ≤ (91643420060333494665472467900595747302898364743814452523444547563182324844706327740432758998453524888986609247275618892318467174692674952987015717140497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30626272984425847761825329912550443116149676760605448677265759752587685763608961499265534605106949851636674678775758531685109665169924545643840559644672 rfl
  have hInt115 : (91643420060333494665472467900595747302898364743814452523444547563182324844706327740432758998453524888986609247275618892318467174692674952987015717140497 : Int) * 1099511627776 < ((1268084484931 : Int)+1) * 79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48834525694890208758601720196530877758750076814892268449456693859588663619107948921899680356596079670979871265123062071786857558638075454356159440355327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) + ((q11EdgeS001G005082P03LogK : Rat) * L2.lo))) = N3.frac (1268084484931) 1099511627776 := root129_rdn_cert (1268084484931 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268084484936 : Int)-1) * 79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 < (91643420060645700284780552939955656825090836740150736662453039693408786458296830147217934960717545149474740834183528941637600655007346083454700413306863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56056786953408378144164277338152440681554744431092420962958525571555113410755849230104741645443929211168679840249369560401348124575992993448908122226687 rfl
  have hInt119 : (91643420060645700284780552939955656825090836740150736662453039693408786458296830147217934960717545149474740834183528941637600655007346083454700413306863 : Int) * 1099511627776 ≤ (1268084484936 : Int) * 79460798679316056520427050109081320874899753575497717126722453612176349382716910421165214961703029522616545943898820603471967223808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23404011725907678376262772770928880193345009144405296163763928040621235971961061191060473316259100311447866103649451043070619099232007006551091877773312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) + ((q11EdgeS001G005082P03LogUp - q11EdgeS001G005082P03LogDown) / q11EdgeS001G005082P03LogDown)) + ((q11EdgeS001G005082P03LogK : Rat) * L2.hi))) = N3.frac (1268084484936) 1099511627776 := root129_rup_cert (1268084484936 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082P03LogPositive.lo = N3.frac (1268084484931) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G005082P03LogPositive.hi = N3.frac (158510560617) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268084484931 : Int) * 1099511627776 = (1268084484931 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) + ((q11EdgeS001G005082P03LogK : Rat) * L2.lo))) = q11EdgeS001G005082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268084484936 : Int) * 137438953472 = (158510560617 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082P03LogY * q11EdgeS001G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P03LogY) * q11EdgeS001G005082P03LogP6) / ((1 : Rat) - (q11EdgeS001G005082P03LogY ^ 2))))) + ((q11EdgeS001G005082P03LogUp - q11EdgeS001G005082P03LogDown) / q11EdgeS001G005082P03LogDown)) + ((q11EdgeS001G005082P03LogK : Rat) * L2.hi))) = q11EdgeS001G005082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082P03LogValue : QI := ⟨((1268084484931 : Rat) / 1099511627776), ((158510560617 : Rat) / 137438953472)⟩
theorem q11EdgeS001G005082P03LogValue_exact : logI q11EdgeS001G005082P03LogArgument = q11EdgeS001G005082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P03LogArgument q11EdgeS001G005082P03LogK q11EdgeS001G005082P03LogPositive q11EdgeS001G005082P03LogValue q11EdgeS001G005082P03LogK_exact q11EdgeS001G005082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P03LogArgument = N3.frac (4963144279641674177372737210241593443057121) (1566311272210705452581051789294219626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566311272210705452581051789294219626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566311272210705452581051789294219626562499 rfl
  have hInt7 : (0 : Int) * 1566311272210705452581051789294219626562500 < (4963144279641674177372737210241593443057121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4963144279641674177372737210241593443057120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P03LogPositive.lo = N3.frac (1268084484931) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G005082P03LogPositive.hi = N3.frac (158510560617) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G005082P03LogValue.lo = N3.frac (1268084484931) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G005082P03LogValue.hi = N3.frac (158510560617) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268084484931 : Int) * 1099511627776 = (1268084484931 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G005082P03LogPositive.lo = q11EdgeS001G005082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158510560617 : Int) * 137438953472 = (158510560617 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G005082P03LogPositive.hi = q11EdgeS001G005082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P03AtanMagnitude : Rat := ((2225568920500718500239 : Rat) / 99936278412500000000)
def q11EdgeS001G005082P03AtanReduced : Rat := ((99936278412500000000 : Rat) / 2225568920500718500239)
def q11EdgeS001G005082P03AtanRatio : Rat := ((99936278412500000000 : Rat) / 2225568920500718500239)
def q11EdgeS001G005082P03AtanDown : Rat := ((24686069961 : Rat) / 549755813888)
def q11EdgeS001G005082P03AtanUp : Rat := ((49372139923 : Rat) / 1099511627776)
def q11EdgeS001G005082P03AtanIndex : Nat := 0
theorem q11EdgeS001G005082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P03AtanArgument = q11EdgeS001G005082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P03AtanArgument = N3.frac (2225568920500718500239) (99936278412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (99936278412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99936278412499999999 rfl
  have hInt5 : (0 : Int) * 99936278412500000000 ≤ (2225568920500718500239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225568920500718500239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P03AtanMagnitude = N3.frac (2225568920500718500239) (99936278412500000000) := rfl
  have hInt8 : (99936278412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99936278412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225568920500718500239 : Int) * 99936278412500000000 = (2225568920500718500239 : Int) * 99936278412500000000 := rfl
  have hBridge11 : q11EdgeS001G005082P03AtanArgument = q11EdgeS001G005082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P03AtanMagnitude = q11EdgeS001G005082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P03AtanMagnitude = N3.frac (2225568920500718500239) (99936278412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (99936278412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99936278412499999999 rfl
  have hInt5 : (1 : Int) * 99936278412500000000 < (2225568920500718500239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2125632642088218500238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (99936278412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 99936278412500000000 * (2225568920500718500239 : Int) = (99936278412500000000 : Int) * 1 * (2225568920500718500239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P03AtanMagnitude) = N3.frac (99936278412500000000) (2225568920500718500239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P03AtanReduced = N3.frac (99936278412500000000) (2225568920500718500239) := rfl
  have hInt14 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (99936278412500000000 : Int) * 2225568920500718500239 = (99936278412500000000 : Int) * 2225568920500718500239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P03AtanMagnitude) = q11EdgeS001G005082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P03AtanIndex_exact : atIdx q11EdgeS001G005082P03AtanReduced = q11EdgeS001G005082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P03AtanReduced = N3.frac (99936278412500000000) (2225568920500718500239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2225568920500718500239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225568920500718500238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (99936278412500000000 : Int) * 8 < (1 : Int) * 2225568920500718500239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426078693200718500238 rfl
  have hBridge13 : q11EdgeS001G005082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P03AtanIndex]
theorem q11EdgeS001G005082P03AtanRatio_exact : (q11EdgeS001G005082P03AtanReduced - (q11EdgeS001G005082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P03AtanReduced * ((q11EdgeS001G005082P03AtanIndex : Rat) / 4)) = q11EdgeS001G005082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P03AtanReduced = N3.frac (99936278412500000000) (2225568920500718500239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((99936278412500000000 : Int) * 1 - (0 : Int) * 2225568920500718500239) * (2225568920500718500239 : Int) = (99936278412500000000 : Int) * 2225568920500718500239 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P03AtanReduced - ((q11EdgeS001G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (99936278412500000000) (2225568920500718500239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99936278412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2225568920500718500239 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P03AtanReduced * ((q11EdgeS001G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P03AtanReduced * ((q11EdgeS001G005082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (99936278412500000000 : Int) * 1 * (2225568920500718500239 : Int) = (99936278412500000000 : Int) * 2225568920500718500239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P03AtanReduced - ((q11EdgeS001G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P03AtanReduced * ((q11EdgeS001G005082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (99936278412500000000) (2225568920500718500239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P03AtanRatio = N3.frac (99936278412500000000) (2225568920500718500239) := rfl
  have hInt35 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2225568920500718500239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (99936278412500000000 : Int) * 2225568920500718500239 = (99936278412500000000 : Int) * 2225568920500718500239 := rfl
  have hBridge38 : ((q11EdgeS001G005082P03AtanReduced - ((q11EdgeS001G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P03AtanReduced * ((q11EdgeS001G005082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P03AtanDown_exact : rdn q11EdgeS001G005082P03AtanRatio = q11EdgeS001G005082P03AtanDown := by
  have hBridge1 : q11EdgeS001G005082P03AtanRatio = N3.frac (99936278412500000000) (2225568920500718500239) := rfl
  have hInt2 : 0 < (2225568920500718500239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49372139922 : Int) * 2225568920500718500239 ≤ (99936278412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2187436090266101558642 rfl
  have hInt4 : (99936278412500000000 : Int) * 1099511627776 < ((49372139922 : Int)+1) * 2225568920500718500239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38132830234616941596 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P03AtanRatio) = N3.frac (49372139922) 1099511627776 := root129_rdn_cert (49372139922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49372139922 : Int) * 549755813888 = (24686069961 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P03AtanRatio) = q11EdgeS001G005082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P03AtanUp_exact : rup q11EdgeS001G005082P03AtanRatio = q11EdgeS001G005082P03AtanUp := by
  have hBridge1 : q11EdgeS001G005082P03AtanRatio = N3.frac (99936278412500000000) (2225568920500718500239) := rfl
  have hInt2 : 0 < (2225568920500718500239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49372139923 : Int)-1) * 2225568920500718500239 < (99936278412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187436090266101558641 rfl
  have hInt4 : (99936278412500000000 : Int) * 1099511627776 ≤ (49372139923 : Int) * 2225568920500718500239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38132830234616941597 rfl
  have hBridge5 : (rup q11EdgeS001G005082P03AtanRatio) = N3.frac (49372139923) 1099511627776 := root129_rup_cert (49372139923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P03AtanUp = N3.frac (49372139923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49372139923 : Int) * 1099511627776 = (49372139923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P03AtanRatio) = q11EdgeS001G005082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P03AtanH0 : Rat := ((138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179 : Rat) / (55 * 2 ^ 390))
def q11EdgeS001G005082P03AtanH1 : Rat := ((458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663 : Rat) / (165 * 2 ^ 312))
def q11EdgeS001G005082P03AtanH2 : Rat := ((303240155152582483362645555090495112239602062038163004320862276702566859 : Rat) / (55 * 2 ^ 234))
def q11EdgeS001G005082P03AtanH3 : Rat := ((1003209209032826391687945410272862113848654430311 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G005082P03AtanH4 : Rat := ((3319061385489155751568295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G005082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P03AtanP1 : Rat := ((609402050119386541521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G005082P03AtanP2 : Rat := ((371370858689711306304868182396345456993441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G005082P03AtanP3 : Rat := ((226314162640107066411013237857776128342082880134057163771163761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G005082P03AtanP4 : Rat := ((137916314683933523665181098991630317425916447262633413080080808467863589295117020481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G005082P03AtanP5 : Rat := ((84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G005082P03AtanP6 : Rat := ((51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G005082P03AtanH6_exact : hsum (-q11EdgeS001G005082P03AtanDown ^ 2) 6 0 = q11EdgeS001G005082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge8 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (-609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P03AtanH5_exact : hsum (-q11EdgeS001G005082P03AtanDown ^ 2) 5 1 = q11EdgeS001G005082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge8 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (-609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-609402050119386541521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH6)) = q11EdgeS001G005082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P03AtanDown ^ 2) 5 0 q11EdgeS001G005082P03AtanH6 q11EdgeS001G005082P03AtanH5 q11EdgeS001G005082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_afed926e6df32a51 : q11EdgeS001G005082P03AtanH4 = N3.frac (3319061385489155751568295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanH4_exact : hsum (-q11EdgeS001G005082P03AtanDown ^ 2) 4 2 = q11EdgeS001G005082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge8 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (-609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P03AtanH4 = N3.frac (3319061385489155751568295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_afed926e6df32a51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-609402050119386541521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-609402050119386541521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH5) = N3.frac (-609402050119386541521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-609402050119386541521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319061385489155751568295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH5)) = N3.frac (3319061385489155751568295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319061385489155751568295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319061385489155751568295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH5)) = q11EdgeS001G005082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P03AtanDown ^ 2) 4 1 q11EdgeS001G005082P03AtanH5 q11EdgeS001G005082P03AtanH4 q11EdgeS001G005082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a1bf2df69c825b5 : q11EdgeS001G005082P03AtanH3 = N3.frac (1003209209032826391687945410272862113848654430311) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanH3_exact : hsum (-q11EdgeS001G005082P03AtanDown ^ 2) 3 3 = q11EdgeS001G005082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge8 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (-609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P03AtanH3 = N3.frac (1003209209032826391687945410272862113848654430311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a1bf2df69c825b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P03AtanH4 = N3.frac (3319061385489155751568295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_afed926e6df32a51
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-609402050119386541521 : Int) * (3319061385489155751568295 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-224738090309909225298273174226066023542741855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH4) = N3.frac (-224738090309909225298273174226066023542741855) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-224738090309909225298273174226066023542741855 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003209209032826391687945410272862113848654430311 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH4)) = N3.frac (1003209209032826391687945410272862113848654430311) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003209209032826391687945410272862113848654430311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003209209032826391687945410272862113848654430311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH4)) = q11EdgeS001G005082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P03AtanDown ^ 2) 3 2 q11EdgeS001G005082P03AtanH4 q11EdgeS001G005082P03AtanH3 q11EdgeS001G005082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2100fe80062f6443 : q11EdgeS001G005082P03AtanH2 = N3.frac (303240155152582483362645555090495112239602062038163004320862276702566859) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanH2_exact : hsum (-q11EdgeS001G005082P03AtanDown ^ 2) 2 4 = q11EdgeS001G005082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge8 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (-609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P03AtanH2 = N3.frac (303240155152582483362645555090495112239602062038163004320862276702566859) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2100fe80062f6443
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P03AtanH3 = N3.frac (1003209209032826391687945410272862113848654430311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a1bf2df69c825b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-609402050119386541521 : Int) * (1003209209032826391687945410272862113848654430311 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-87336821240464656896740569938801533649346547466800821257757828920433 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH3) = N3.frac (-87336821240464656896740569938801533649346547466800821257757828920433) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-87336821240464656896740569938801533649346547466800821257757828920433 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303240155152582483362645555090495112239602062038163004320862276702566859 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH3)) = N3.frac (303240155152582483362645555090495112239602062038163004320862276702566859) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303240155152582483362645555090495112239602062038163004320862276702566859 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303240155152582483362645555090495112239602062038163004320862276702566859 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH3)) = q11EdgeS001G005082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P03AtanDown ^ 2) 2 3 q11EdgeS001G005082P03AtanH3 q11EdgeS001G005082P03AtanH2 q11EdgeS001G005082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9002904419165a29 : q11EdgeS001G005082P03AtanH1 = N3.frac (458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanH1_exact : hsum (-q11EdgeS001G005082P03AtanDown ^ 2) 1 5 = q11EdgeS001G005082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge8 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (-609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P03AtanH1 = N3.frac (458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9002904419165a29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P03AtanH2 = N3.frac (303240155152582483362645555090495112239602062038163004320862276702566859) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2100fe80062f6443
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-609402050119386541521 : Int) * (303240155152582483362645555090495112239602062038163004320862276702566859 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-184795172228504621529245365435887432177011075420124519947328694592130210740734539279282052539 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH2) = N3.frac (-184795172228504621529245365435887432177011075420124519947328694592130210740734539279282052539) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-184795172228504621529245365435887432177011075420124519947328694592130210740734539279282052539 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH2)) = N3.frac (458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH2)) = q11EdgeS001G005082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P03AtanDown ^ 2) 1 4 q11EdgeS001G005082P03AtanH2 q11EdgeS001G005082P03AtanH1 q11EdgeS001G005082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_783ea53406035074 : q11EdgeS001G005082P03AtanH0 = N3.frac (138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanH0_exact : hsum (-q11EdgeS001G005082P03AtanDown ^ 2) 0 6 = q11EdgeS001G005082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge8 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (-609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P03AtanH0 = N3.frac (138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_783ea53406035074
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P03AtanH1 = N3.frac (458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9002904419165a29
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-609402050119386541521 : Int) * (458349079231947511649967708588557049825143766498801744983467734346778628578462289551157914707663 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-93106289518093983490242074812320257921703915794505966001801992247999443759019663217849079478135673915674728442125141 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH1) = N3.frac (-93106289518093983490242074812320257921703915794505966001801992247999443759019663217849079478135673915674728442125141) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-93106289518093983490242074812320257921703915794505966001801992247999443759019663217849079478135673915674728442125141 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH1)) = N3.frac (138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P03AtanDown ^ 2)) * q11EdgeS001G005082P03AtanH1)) = q11EdgeS001G005082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P03AtanDown ^ 2) 0 5 q11EdgeS001G005082P03AtanH1 q11EdgeS001G005082P03AtanH0 q11EdgeS001G005082P03AtanH1_exact hBridge33
theorem q11EdgeS001G005082P03AtanP0_exact : (q11EdgeS001G005082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a12fd942cfba746 : q11EdgeS001G005082P03AtanP1 = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanP1_exact : (q11EdgeS001G005082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P03AtanP1 = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7a12fd942cfba746
  have hBridge2 : q11EdgeS001G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge10 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (609402050119386541521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P03AtanP0 * (q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609402050119386541521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (609402050119386541521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P03AtanP0 * (q11EdgeS001G005082P03AtanDown ^ 2)) = q11EdgeS001G005082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03AtanDown ^ 2) 0 q11EdgeS001G005082P03AtanP0 q11EdgeS001G005082P03AtanP1 q11EdgeS001G005082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d66c7520a5b5335b : q11EdgeS001G005082P03AtanP2 = N3.frac (371370858689711306304868182396345456993441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanP2_exact : (q11EdgeS001G005082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P03AtanP2 = N3.frac (371370858689711306304868182396345456993441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d66c7520a5b5335b
  have hBridge2 : q11EdgeS001G005082P03AtanP1 = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7a12fd942cfba746
  have hBridge3 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge10 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (609402050119386541521 : Int) * (609402050119386541521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (371370858689711306304868182396345456993441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P03AtanP1 * (q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (371370858689711306304868182396345456993441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (371370858689711306304868182396345456993441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (371370858689711306304868182396345456993441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P03AtanP1 * (q11EdgeS001G005082P03AtanDown ^ 2)) = q11EdgeS001G005082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03AtanDown ^ 2) 1 q11EdgeS001G005082P03AtanP1 q11EdgeS001G005082P03AtanP2 q11EdgeS001G005082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5e6a4be84e6ddb77 : q11EdgeS001G005082P03AtanP3 = N3.frac (226314162640107066411013237857776128342082880134057163771163761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanP3_exact : (q11EdgeS001G005082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P03AtanP3 = N3.frac (226314162640107066411013237857776128342082880134057163771163761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5e6a4be84e6ddb77
  have hBridge2 : q11EdgeS001G005082P03AtanP2 = N3.frac (371370858689711306304868182396345456993441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d66c7520a5b5335b
  have hBridge3 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge10 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (371370858689711306304868182396345456993441 : Int) * (609402050119386541521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (226314162640107066411013237857776128342082880134057163771163761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P03AtanP2 * (q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (226314162640107066411013237857776128342082880134057163771163761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226314162640107066411013237857776128342082880134057163771163761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (226314162640107066411013237857776128342082880134057163771163761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P03AtanP2 * (q11EdgeS001G005082P03AtanDown ^ 2)) = q11EdgeS001G005082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03AtanDown ^ 2) 2 q11EdgeS001G005082P03AtanP2 q11EdgeS001G005082P03AtanP3 q11EdgeS001G005082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_739b2c50f1d2e98b : q11EdgeS001G005082P03AtanP4 = N3.frac (137916314683933523665181098991630317425916447262633413080080808467863589295117020481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanP4_exact : (q11EdgeS001G005082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P03AtanP4 = N3.frac (137916314683933523665181098991630317425916447262633413080080808467863589295117020481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_739b2c50f1d2e98b
  have hBridge2 : q11EdgeS001G005082P03AtanP3 = N3.frac (226314162640107066411013237857776128342082880134057163771163761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5e6a4be84e6ddb77
  have hBridge3 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge10 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226314162640107066411013237857776128342082880134057163771163761 : Int) * (609402050119386541521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (137916314683933523665181098991630317425916447262633413080080808467863589295117020481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P03AtanP3 * (q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (137916314683933523665181098991630317425916447262633413080080808467863589295117020481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137916314683933523665181098991630317425916447262633413080080808467863589295117020481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (137916314683933523665181098991630317425916447262633413080080808467863589295117020481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P03AtanP3 * (q11EdgeS001G005082P03AtanDown ^ 2)) = q11EdgeS001G005082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03AtanDown ^ 2) 3 q11EdgeS001G005082P03AtanP3 q11EdgeS001G005082P03AtanP4 q11EdgeS001G005082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f29db4dfecf920ab : q11EdgeS001G005082P03AtanP5 = N3.frac (84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanP5_exact : (q11EdgeS001G005082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P03AtanP5 = N3.frac (84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f29db4dfecf920ab
  have hBridge2 : q11EdgeS001G005082P03AtanP4 = N3.frac (137916314683933523665181098991630317425916447262633413080080808467863589295117020481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_739b2c50f1d2e98b
  have hBridge3 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge10 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137916314683933523665181098991630317425916447262633413080080808467863589295117020481 : Int) * (609402050119386541521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P03AtanP4 * (q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P03AtanP4 * (q11EdgeS001G005082P03AtanDown ^ 2)) = q11EdgeS001G005082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03AtanDown ^ 2) 4 q11EdgeS001G005082P03AtanP4 q11EdgeS001G005082P03AtanP5 q11EdgeS001G005082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2641f884a5af8914 : q11EdgeS001G005082P03AtanP6 = N3.frac (51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanP6_exact : (q11EdgeS001G005082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P03AtanP6 = N3.frac (51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2641f884a5af8914
  have hBridge2 : q11EdgeS001G005082P03AtanP5 = N3.frac (84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f29db4dfecf920ab
  have hBridge3 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24686069961 : Int) * (24686069961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (609402050119386541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P03AtanDown ^ 2) = (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanDown) := pow_two q11EdgeS001G005082P03AtanDown
  have hBridge10 : (q11EdgeS001G005082P03AtanDown ^ 2) = N3.frac (609402050119386541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84046484913299543214721606961409427658252890213417274102095249608460442374986212068558965338208713891601 : Int) * (609402050119386541521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P03AtanP5 * (q11EdgeS001G005082P03AtanDown ^ 2)) = N3.frac (51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P03AtanP5 * (q11EdgeS001G005082P03AtanDown ^ 2)) = q11EdgeS001G005082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P03AtanDown ^ 2) 5 q11EdgeS001G005082P03AtanP5 q11EdgeS001G005082P03AtanP6 q11EdgeS001G005082P03AtanP5_exact hBridge19
def q11EdgeS001G005082P03AtanSeries : QI := ⟨((13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Rat) / (715 * 2 ^ 507)), ((13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G005082P03AtanShifted : QI := ⟨((13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Rat) / (715 * 2 ^ 507)), ((13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G005082P03AtanPositive : QI := ⟨((8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317 : Rat) / (13637542724609375 * 2 ^ 507)), ((8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS001G005082P03AtanValue : QI := ⟨((838884914939 : Rat) / 549755813888), ((209721228735 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_35143a0cfb7ddfa0 : q11EdgeS001G005082P03AtanSeries.lo = N3.frac (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19c80ce08101f78b : q11EdgeS001G005082P03AtanSeries.hi = N3.frac (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanSeries_exact : atser q11EdgeS001G005082P03AtanRatio = q11EdgeS001G005082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P03AtanRatio q11EdgeS001G005082P03AtanDown q11EdgeS001G005082P03AtanUp q11EdgeS001G005082P03AtanH0 q11EdgeS001G005082P03AtanP6 q11EdgeS001G005082P03AtanSeries
    q11EdgeS001G005082P03AtanDown_exact q11EdgeS001G005082P03AtanUp_exact q11EdgeS001G005082P03AtanH0_exact q11EdgeS001G005082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P03AtanDown = N3.frac (24686069961) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082P03AtanUp = N3.frac (49372139923) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P03AtanH0 = N3.frac (138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_783ea53406035074
  have hBridge7 : q11EdgeS001G005082P03AtanP6 = N3.frac (51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2641f884a5af8914
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24686069961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24686069961 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (24686069961 : Int) * (138601955521790472843731979077693200335958978316243866305176190790696941191911161688960368137716767381723655797437867179 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (3421537570742329872603638255844922597987472042740878066346710022290628598212221664750458569203991402387992959784234433731419710019 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanH0) = N3.frac (3421537570742329872603638255844922597987472042740878066346710022290628598212221664750458569203991402387992959784234433731419710019) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24686069961 : Int) * (51218100211492833059910673462691871052220159994284278819011150352545923437700787952801893281908859787391981610833632279665121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1264373605090420973167048589510637652181097553993515067048539714442038480448431276387693503530458008337298043775464521987561094657530281 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanP6) = N3.frac (1264373605090420973167048589510637652181097553993515067048539714442038480448431276387693503530458008337298043775464521987561094657530281) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1264373605090420973167048589510637652181097553993515067048539714442038480448431276387693503530458008337298043775464521987561094657530281 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1264373605090420973167048589510637652181097553993515067048539714442038480448431276387693503530458008337298043775464521987561094657530281 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanP6) / (13 : Rat)) = N3.frac (1264373605090420973167048589510637652181097553993515067048539714442038480448431276387693503530458008337298043775464521987561094657530281) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3421537570742329872603638255844922597987472042740878066346710022290628598212221664750458569203991402387992959784234433731419710019 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1264373605090420973167048589510637652181097553993515067048539714442038480448431276387693503530458008337298043775464521987561094657530281 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanH0) - ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanP6) / (13 : Rat))) = N3.frac (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3421537570742329872603638255844922597987472042740878066346710022290628598212221664750458569203991402387992959784234433731419710019 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1264373605090420973167048589510637652181097553993515067048539714442038480448431276387693503530458008337298043775464521987561094657530281 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13443251614168734845285965761629994527446077660595141398393235739942177734549924387756542496280534141699092701450559517962268524229498722634913959371391823 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanH0) + ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanP6) / (13 : Rat))) = N3.frac (13443251614168734845285965761629994527446077660595141398393235739942177734549924387756542496280534141699092701450559517962268524229498722634913959371391823) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49372139923 : Int) * 549755813888 - (24686069961 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G005082P03AtanUp - q11EdgeS001G005082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((13443251614168734845285965761629994527446077660595141398393235739942177734549924387756542496280534141699092701450559517962268524229498722634913959371391823 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanH0) + ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P03AtanUp - q11EdgeS001G005082P03AtanDown)) = N3.frac (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P03AtanSeries.lo = N3.frac (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35143a0cfb7ddfa0
  have hBridge52 : q11EdgeS001G005082P03AtanSeries.hi = N3.frac (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19c80ce08101f78b
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanH0) - ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanP6) / (13 : Rat))) = q11EdgeS001G005082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanH0) + ((q11EdgeS001G005082P03AtanDown * q11EdgeS001G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P03AtanUp - q11EdgeS001G005082P03AtanDown)) = q11EdgeS001G005082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1f0bb975b3cb1976 : q11EdgeS001G005082P03AtanShifted.lo = N3.frac (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fac70da67443f03 : q11EdgeS001G005082P03AtanShifted.hi = N3.frac (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanShifted_exact : atanS q11EdgeS001G005082P03AtanReduced = q11EdgeS001G005082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P03AtanReduced q11EdgeS001G005082P03AtanRatio q11EdgeS001G005082P03AtanIndex q11EdgeS001G005082P03AtanSeries q11EdgeS001G005082P03AtanShifted
    q11EdgeS001G005082P03AtanIndex_exact q11EdgeS001G005082P03AtanRatio_exact q11EdgeS001G005082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P03AtanSeries.lo = N3.frac (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35143a0cfb7ddfa0
  have hBridge5 : q11EdgeS001G005082P03AtanSeries.hi = N3.frac (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19c80ce08101f78b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P03AtanSeries.lo) = N3.frac (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P03AtanSeries.hi) = N3.frac (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P03AtanShifted.lo = N3.frac (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f0bb975b3cb1976
  have hBridge17 : q11EdgeS001G005082P03AtanShifted.hi = N3.frac (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0fac70da67443f03
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P03AtanSeries.lo) = q11EdgeS001G005082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P03AtanSeries.hi) = q11EdgeS001G005082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a43a4f2056c66505 : q11EdgeS001G005082P03AtanPositive.lo = N3.frac (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d1c440d9443d391 : q11EdgeS001G005082P03AtanPositive.hi = N3.frac (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P03AtanPositive_exact : atanP q11EdgeS001G005082P03AtanMagnitude = q11EdgeS001G005082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P03AtanMagnitude q11EdgeS001G005082P03AtanReduced q11EdgeS001G005082P03AtanShifted q11EdgeS001G005082P03AtanPositive
    q11EdgeS001G005082P03AtanReduced_exact q11EdgeS001G005082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P03AtanMagnitude = N3.frac (2225568920500718500239) (99936278412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99936278412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99936278412499999999 rfl
  have hInt7 : (1 : Int) * 99936278412500000000 < (2225568920500718500239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2125632642088218500238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P03AtanShifted.lo = N3.frac (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f0bb975b3cb1976
  have hBridge24 : q11EdgeS001G005082P03AtanShifted.hi = N3.frac (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0fac70da67443f03
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (13443251614441201912360664790614106102067917737329790772417339056942214017036757980683316473134296210020674337116975076525721372785436869926258090718315343 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P03AtanShifted.hi) = N3.frac (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (13443251614168734706204869201683687479070732814424999658472504800655520359210555799132309646953093739052807313100178600859483708928401304003193547043060913 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P03AtanShifted.lo) = N3.frac (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P03AtanPositive.lo = N3.frac (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a43a4f2056c66505
  have hBridge46 : q11EdgeS001G005082P03AtanPositive.hi = N3.frac (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d1c440d9443d391
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P03AtanShifted.hi) = q11EdgeS001G005082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P03AtanShifted.lo) = q11EdgeS001G005082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P03AtanValue_exact : atanI q11EdgeS001G005082P03AtanArgument = q11EdgeS001G005082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P03AtanArgument q11EdgeS001G005082P03AtanMagnitude q11EdgeS001G005082P03AtanPositive q11EdgeS001G005082P03AtanValue
    q11EdgeS001G005082P03AtanMagnitude_exact q11EdgeS001G005082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P03AtanArgument = N3.frac (2225568920500718500239) (99936278412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99936278412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99936278412499999999 rfl
  have hInt7 : (0 : Int) * 99936278412500000000 ≤ (2225568920500718500239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225568920500718500239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P03AtanPositive.lo = N3.frac (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a43a4f2056c66505
  have hBridge10 : q11EdgeS001G005082P03AtanPositive.hi = N3.frac (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d1c440d9443d391
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1677769829878 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1095124902764566464138207597209362617440254841605517479855397482553024840579207833603860171759116569347829998591757503841173486423940863232577306303001678447639099604992 rfl
  have hInt13 : (8719196792093803874995724499977663234056562146498994729006954682835651722948317259093985989055450423913272631823489032026010225478573317547673594283262362372583267350317 : Int) * 1099511627776 < ((1677769829878 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4618923643733825716182667972204048988601979198728445714677203416345255590156491157464348119288299134663117216132865178706654488259428414192056231847398321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P03AtanPositive.lo) = N3.frac (1677769829878) 1099511627776 := root129_rdn_cert (1677769829878 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1677769829880 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1095127850919878685741054844111052622390761105412860721180083916019164773517125125158937219176576432512426452807259234551860429585308341871118914072540431907781601132543 rfl
  have hInt17 : (8719196792099000774555769725714351717155836219683448702510051638260074942733888477805682569015624632502491752197503509145045629884430538281638177876071116070192274884819 : Int) * 1099511627776 ≤ (1677769829880 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4618920695578513494579820725302358983651472934921102473352516982879115657218573865909271071870839271498520761917363447995967545098060935553514624077859568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS001G005082P03AtanPositive.hi) = N3.frac (1677769829880) 1099511627776 := root129_rup_cert (1677769829880 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P03AtanValue.lo = N3.frac (838884914939) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G005082P03AtanValue.hi = N3.frac (209721228735) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677769829878 : Int) * 549755813888 = (838884914939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P03AtanPositive.lo) = q11EdgeS001G005082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677769829880 : Int) * 137438953472 = (209721228735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P03AtanPositive.hi) = q11EdgeS001G005082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P03 : EV := ⟨⟨((-346882846709 : Rat) / 549755813888), ((-693765693413 : Rat) / 1099511627776)⟩, ⟨((1268084484931 : Rat) / 2199023255552), ((158510560617 : Rat) / 274877906944)⟩, ⟨((838884914939 : Rat) / 549755813888), ((209721228735 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G005082P03AtU_exact : edge q11EdgeS001G005082P03U q11EdgeS001G005082Y = q11EdgeS001G005082P03 := by
  refine q11Edge082_exact q11EdgeS001G005082P03U q11EdgeS001G005082Y q11EdgeS001G005082P03LogArgument q11EdgeS001G005082P03AtanArgument q11EdgeS001G005082P03LogValue q11EdgeS001G005082P03AtanValue q11EdgeS001G005082P03
    q11EdgeS001G005082P03LogArgument_exact q11EdgeS001G005082P03AtanArgument_exact q11EdgeS001G005082P03LogValue_exact q11EdgeS001G005082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P03U = N3.frac (2225568920500718500239) (1251523580365430211250) := rfl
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
  have hInt17 : 0 < (1251523580365430211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251523580365430211249 rfl
  have hInt18 : (0 : Int) * 1251523580365430211250 ≤ (2225568920500718500239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225568920500718500239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P03LogValue.lo = N3.frac (1268084484931) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G005082P03LogValue.hi = N3.frac (158510560617) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268084484931 : Int) * (2199023255552 : Int) = (1268084484931 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.lo) = N3.frac (1268084484931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158510560617 : Int) * (274877906944 : Int) = (158510560617 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.hi) = N3.frac (158510560617) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P03AtanValue.lo = N3.frac (838884914939) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G005082P03AtanValue.hi = N3.frac (209721228735) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268084484931 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930938770621 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930938770621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251523580365430211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752129458095283448980030095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2225568920500718500239 : Int) * (-930938770621 : Int) * (2752129458095283448980030095360000 : Int) = (-2071868394783244964359685554678419 : Int) * 1251523580365430211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2071868394783244964359685554678419) (2752129458095283448980030095360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (838884914939 : Int) * (4300202278273880389031297024 : Int) = (523968977596189277839609375 : Int) * 1001218864292344169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P03AtanValue.lo) = N3.frac (523968977596189277839609375) (4300202278273880389031297024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752129458095283448980030095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752129458095283448980030095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2071868394783244964359685554678419 : Int) * 4300202278273880389031297024 + (523968977596189277839609375 : Int) * 2752129458095283448980030095360000) * (2752129458095283448980030095360000 : Int) = (-1736528249121683826542335554678419 : Int) * 2752129458095283448980030095360000 * 4300202278273880389031297024 := rfl
  have hBridge57 : ((q11EdgeS001G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P03AtanValue.lo)) = N3.frac (-1736528249121683826542335554678419) (2752129458095283448980030095360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158510560617 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116367346327 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.hi) - (1 : Rat)) = N3.frac (-116367346327) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251523580365430211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344016182261910431122503761920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2225568920500718500239 : Int) * (-116367346327 : Int) * (344016182261910431122503761920000 : Int) = (-258983549346514639969647745272153 : Int) * 1251523580365430211250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.hi) - (1 : Rat))) = N3.frac (-258983549346514639969647745272153) (344016182261910431122503761920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075050569568470097257824256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (209721228735 : Int) * (1075050569568470097257824256 : Int) = (130992244399203469894921875 : Int) * 1001218864292344169 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P03AtanValue.hi) = N3.frac (130992244399203469894921875) (1075050569568470097257824256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344016182261910431122503761920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075050569568470097257824256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344016182261910431122503761920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-258983549346514639969647745272153 : Int) * 1075050569568470097257824256 + (130992244399203469894921875 : Int) * 344016182261910431122503761920000) * (344016182261910431122503761920000 : Int) = (-217066031138769529603272745272153 : Int) * 344016182261910431122503761920000 * 1075050569568470097257824256 := rfl
  have hBridge77 : ((q11EdgeS001G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P03AtanValue.hi)) = N3.frac (-217066031138769529603272745272153) (344016182261910431122503761920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752129458095283448980030095360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-693765693418 : Int) * 2752129458095283448980030095360000 ≤ (-1736528249121683826542335554678419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789069077313404440670737432313856 rfl
  have hInt80 : (-1736528249121683826542335554678419 : Int) * 1099511627776 < ((-693765693418 : Int)+1) * 2752129458095283448980030095360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963060380781879008309292663046143 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P03AtanValue.lo))) = N3.frac (-693765693418) 1099511627776 := root129_rdn_cert (-693765693418 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344016182261910431122503761920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-693765693413 : Int)-1) * 344016182261910431122503761920000 < (-217066031138769529603272745272153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306908772259273117171214840758271 rfl
  have hInt84 : (-217066031138769529603272745272153 : Int) * 1099511627776 ≤ (-693765693413 : Int) * 344016182261910431122503761920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37107410002637313951288921161728 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P03AtanValue.hi))) = N3.frac (-693765693413) 1099511627776 := root129_rup_cert (-693765693413 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P03.g.lo = N3.frac (-346882846709) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-693765693418 : Int) * 549755813888 = (-346882846709 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P03AtanValue.lo))) = q11EdgeS001G005082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P03.g.hi = N3.frac (-693765693413) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-693765693413 : Int) * 1099511627776 = (-693765693413 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P03AtanValue.hi))) = q11EdgeS001G005082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P03.l.lo = N3.frac (1268084484931) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268084484931 : Int) * 2199023255552 = (1268084484931 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.lo) = q11EdgeS001G005082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P03.l.hi = N3.frac (158510560617) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158510560617 : Int) * 274877906944 = (158510560617 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P03LogValue.hi) = q11EdgeS001G005082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P03.a.lo = N3.frac (838884914939) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838884914939 : Int) * 549755813888 = (838884914939 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G005082P03AtanValue.lo = q11EdgeS001G005082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P03.a.hi = N3.frac (209721228735) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209721228735 : Int) * 137438953472 = (209721228735 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G005082P03AtanValue.hi = q11EdgeS001G005082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P03_exact : edge (q11EdgeS001G005082X - pinnedEdge 3) q11EdgeS001G005082Y = q11EdgeS001G005082P03 := by
  rw [q11EdgeS001G005082P03U_exact]
  exact q11EdgeS001G005082P03AtU_exact

end Li2Lean.P0.Q11Data
end
