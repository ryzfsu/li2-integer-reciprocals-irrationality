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
def q11EdgeS001G017082P03U : Rat := ((556215716549784916791 : Rat) / 313108595782011201250)
def q11EdgeS001G017082P03LogArgument : Rat := ((310373278693379722478552991942886793737681 : Rat) / 98036992752582882606841006380468001562500)
def q11EdgeS001G017082P03AtanArgument : Rat := ((556215716549784916791 : Rat) / 31580933431250000000)
theorem q11EdgeS001G017082P03U_exact : q11EdgeS001G017082X - pinnedEdge 3 = q11EdgeS001G017082P03U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313108595782011201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (20 : Int) * 1252434383128044805000) * (313108595782011201250 : Int) = (556215716549784916791 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 3) = N3.frac (556215716549784916791) (313108595782011201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P03U = N3.frac (556215716549784916791) (313108595782011201250) := rfl
  have hInt9 : (313108595782011201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313108595782011201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556215716549784916791 : Int) * 313108595782011201250 = (556215716549784916791 : Int) * 313108595782011201250 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 3) = q11EdgeS001G017082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P03LogArgument_exact : q11EdgeS001G017082P03U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P03LogArgument := by
  have hBridge1 : q11EdgeS001G017082P03U = N3.frac (556215716549784916791) (313108595782011201250) := rfl
  have hInt2 : (313108595782011201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313108595782011201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98036992752582882606841006380468001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556215716549784916791 : Int) * (556215716549784916791 : Int) * (98036992752582882606841006380468001562500 : Int) = (309375923336990678580076429442886793737681 : Int) * 313108595782011201250 * 313108595782011201250 := rfl
  have hBridge6 : (q11EdgeS001G017082P03U * q11EdgeS001G017082P03U) = N3.frac (309375923336990678580076429442886793737681) (98036992752582882606841006380468001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03U ^ 2) = (q11EdgeS001G017082P03U * q11EdgeS001G017082P03U) := pow_two q11EdgeS001G017082P03U
  have hBridge8 : (q11EdgeS001G017082P03U ^ 2) = N3.frac (309375923336990678580076429442886793737681) (98036992752582882606841006380468001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (98036992752582882606841006380468001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98036992752582882606841006380468001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309375923336990678580076429442886793737681 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 98036992752582882606841006380468001562500) * (98036992752582882606841006380468001562500 : Int) = (310373278693379722478552991942886793737681 : Int) * 98036992752582882606841006380468001562500 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P03U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (310373278693379722478552991942886793737681) (98036992752582882606841006380468001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P03LogArgument = N3.frac (310373278693379722478552991942886793737681) (98036992752582882606841006380468001562500) := rfl
  have hInt23 : (98036992752582882606841006380468001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98036992752582882606841006380468001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310373278693379722478552991942886793737681 : Int) * 98036992752582882606841006380468001562500 = (310373278693379722478552991942886793737681 : Int) * 98036992752582882606841006380468001562500 := rfl
  have hBridge26 : ((q11EdgeS001G017082P03U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P03AtanArgument_exact : q11EdgeS001G017082P03U / q11EdgeS001G017082Y = q11EdgeS001G017082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P03U = N3.frac (556215716549784916791) (313108595782011201250) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (313108595782011201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31580933431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556215716549784916791 : Int) * 250486876625608961 * (31580933431250000000 : Int) = (556215716549784916791 : Int) * 313108595782011201250 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P03U / q11EdgeS001G017082Y) = N3.frac (556215716549784916791) (31580933431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P03AtanArgument = N3.frac (556215716549784916791) (31580933431250000000) := rfl
  have hInt10 : (31580933431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31580933431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556215716549784916791 : Int) * 31580933431250000000 = (556215716549784916791 : Int) * 31580933431250000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P03U / q11EdgeS001G017082Y) = q11EdgeS001G017082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P03LogK : Int := 2
def q11EdgeS001G017082P03LogDown : Rat := ((870230255163 : Rat) / 1099511627776)
def q11EdgeS001G017082P03LogUp : Rat := ((217557563791 : Rat) / 274877906944)
def q11EdgeS001G017082P03LogY : Rat := ((-229281372613 : Rat) / 1969741882939)
theorem q11EdgeS001G017082P03LogK_exact : logRed q11EdgeS001G017082P03LogArgument = q11EdgeS001G017082P03LogK := by
  have hBridge1 : q11EdgeS001G017082P03LogArgument = N3.frac (310373278693379722478552991942886793737681) (98036992752582882606841006380468001562500) := rfl
  have hInt2 : (98036992752582882606841006380468001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10893114898264132652696115231366207702279 : Int) * 310373278693379722478552991942886793737681 + (34486286158230473849748608168328154990894 : Int) * 98036992752582882606841006380468001562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P03LogArgument.num = (310373278693379722478552991942886793737681 : Int) ∧ q11EdgeS001G017082P03LogArgument.den = (98036992752582882606841006380468001562500 : Nat) := N3.canonical hInt2 (-10893114898264132652696115231366207702279) (34486286158230473849748608168328154990894) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310373278693379722478552991942886793737681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310373278693379722478552991942886793737681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310373278693379722478552991942886793737681 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98036992752582882606841006380468001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98036992752582882606841006380468001562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98036992752582882606841006380468001562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98036992752582882606841006380468001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196073985505165765213682012760936003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310373278693379722478552991942886793737681 : Int) * 1 * (196073985505165765213682012760936003125000 : Int) = (310373278693379722478552991942886793737681 : Int) * 98036992752582882606841006380468001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P03LogArgument / pow2z (1 : Int)) = N3.frac (310373278693379722478552991942886793737681) (196073985505165765213682012760936003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196073985505165765213682012760936003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196073985505165765213682012760936003124999 rfl
  have hInt41 : (4 : Int) * 196073985505165765213682012760936003125000 < (310373278693379722478552991942886793737681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146823894059476106580930924784916368713042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G017082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310373278693379722478552991942886793737681 : Int) - (Nat.log2 98036992752582882606841006380468001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G017082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G017082P03LogDown_exact : rdn (q11EdgeS001G017082P03LogArgument / pow2z q11EdgeS001G017082P03LogK) = q11EdgeS001G017082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogArgument = N3.frac (310373278693379722478552991942886793737681) (98036992752582882606841006380468001562500) := rfl
  have hInt10 : (98036992752582882606841006380468001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310373278693379722478552991942886793737681 : Int) * 1 * (392147971010331530427364025521872006250000 : Int) = (310373278693379722478552991942886793737681 : Int) * 98036992752582882606841006380468001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P03LogArgument / pow2z q11EdgeS001G017082P03LogK) = N3.frac (310373278693379722478552991942886793737681) (392147971010331530427364025521872006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392147971010331530427364025521872006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870230255163 : Int) * 392147971010331530427364025521872006250000 ≤ (310373278693379722478552991942886793737681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358502424235643052812951170646968688677456 rfl
  have hInt18 : (310373278693379722478552991942886793737681 : Int) * 1099511627776 < ((870230255163 : Int)+1) * 392147971010331530427364025521872006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33645546774688477614412854874903317572543 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P03LogArgument / pow2z q11EdgeS001G017082P03LogK)) = N3.frac (870230255163) 1099511627776 := root129_rdn_cert (870230255163 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P03LogDown = N3.frac (870230255163) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870230255163 : Int) * 1099511627776 = (870230255163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P03LogArgument / pow2z q11EdgeS001G017082P03LogK)) = q11EdgeS001G017082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P03LogUp_exact : rup (q11EdgeS001G017082P03LogArgument / pow2z q11EdgeS001G017082P03LogK) = q11EdgeS001G017082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogArgument = N3.frac (310373278693379722478552991942886793737681) (98036992752582882606841006380468001562500) := rfl
  have hInt10 : (98036992752582882606841006380468001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310373278693379722478552991942886793737681 : Int) * 1 * (392147971010331530427364025521872006250000 : Int) = (310373278693379722478552991942886793737681 : Int) * 98036992752582882606841006380468001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P03LogArgument / pow2z q11EdgeS001G017082P03LogK) = N3.frac (310373278693379722478552991942886793737681) (392147971010331530427364025521872006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392147971010331530427364025521872006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870230255164 : Int)-1) * 392147971010331530427364025521872006250000 < (310373278693379722478552991942886793737681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358502424235643052812951170646968688677455 rfl
  have hInt18 : (310373278693379722478552991942886793737681 : Int) * 1099511627776 ≤ (870230255164 : Int) * 392147971010331530427364025521872006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33645546774688477614412854874903317572544 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P03LogArgument / pow2z q11EdgeS001G017082P03LogK)) = N3.frac (870230255164) 1099511627776 := root129_rup_cert (870230255164 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P03LogUp = N3.frac (217557563791) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870230255164 : Int) * 274877906944 = (217557563791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P03LogArgument / pow2z q11EdgeS001G017082P03LogK)) = q11EdgeS001G017082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P03LogY_exact : logCoordinate q11EdgeS001G017082P03LogDown = q11EdgeS001G017082P03LogY := by
  have hBridge1 : q11EdgeS001G017082P03LogDown = N3.frac (870230255163) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870230255163 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-229281372613 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P03LogDown - (1 : Rat)) = N3.frac (-229281372613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870230255163 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1969741882939 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P03LogDown + (1 : Rat)) = N3.frac (1969741882939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-229281372613 : Int) * 1099511627776 * (1969741882939 : Int) = (-229281372613 : Int) * 1099511627776 * (1969741882939 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P03LogDown - (1 : Rat)) / (q11EdgeS001G017082P03LogDown + (1 : Rat))) = N3.frac (-229281372613) (1969741882939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P03LogDown = ((q11EdgeS001G017082P03LogDown - (1 : Rat)) / (q11EdgeS001G017082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P03LogDown = N3.frac (-229281372613) (1969741882939) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt23 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-229281372613 : Int) * 1969741882939 = (-229281372613 : Int) * 1969741882939 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P03LogDown = q11EdgeS001G017082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P03LogH0 : Rat := ((3060338868874559473616187901547726736915007275960073741728042480088259412953482586471693767594846056325076547787119739408792588 : Rat) / 3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465)
def q11EdgeS001G017082P03LogH1 : Rat := ((263880421215591531686077962349930959874950733340607744663231182511847156038846105853434300213337838467 : Rat) / 785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665)
def q11EdgeS001G017082P03LogH2 : Rat := ((40871111563920870390587565314873147603841943630691183800620008193547738174048 : Rat) / 202376069009131404084791728554563043293621646140113268583493913519840133590865)
def q11EdgeS001G017082P03LogH3 : Rat := ((1506175214003109651124713685408192210013888421096575 : Rat) / 10432070480188430524137153032396945367931926139011813)
def q11EdgeS001G017082P03LogH4 : Rat := ((43151843469890561090084852 : Rat) / 384108425455003640748494379)
def q11EdgeS001G017082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P03LogP1 : Rat := ((52569947827301346447769 : Rat) / 3879883085404077179277721)
def q11EdgeS001G017082P03LogP2 : Rat := ((2763599414565185556003227030777508994645077361 : Rat) / 15053492756404661650991562817311609477535246953841)
def q11EdgeS001G017082P03LogP3 : Rat := ((145282277039252349436299338318607690772340582819863585052659550857609 : Rat) / 58405791921827245046115938976785871080410287486324175637371980813806676361)
def q11EdgeS001G017082P03LogP4 : Rat := ((7637481724185036339062999521446044522330171346283130040186094676746534596422694469674724321 : Rat) / 226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281)
def q11EdgeS001G017082P03LogP5 : Rat := ((401502015772374892426124785025785343294106156593074514116614940186388527687537837636174334208830079934017700489849 : Rat) / 879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601)
def q11EdgeS001G017082P03LogP6 : Rat := ((21106940021710070408951215585310702552894294144968602371957138663502538113333171672205615188576099236268189680867306833055108767393196881 : Rat) / 3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321)
theorem q11EdgeS001G017082P03LogH6_exact : hsum (q11EdgeS001G017082P03LogY ^ 2) 6 0 = q11EdgeS001G017082P03LogH6 := by
  have hBridge1 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt2 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge6 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge8 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P03LogH5_exact : hsum (q11EdgeS001G017082P03LogY ^ 2) 5 1 = q11EdgeS001G017082P03LogH5 := by
  have hBridge1 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt2 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge6 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge8 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52569947827301346447769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3879883085404077179277721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH6)) = q11EdgeS001G017082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 5 0 q11EdgeS001G017082P03LogH6 q11EdgeS001G017082P03LogH5 q11EdgeS001G017082P03LogH6_exact hBridge32
theorem q11EdgeS001G017082P03LogH4_exact : hsum (q11EdgeS001G017082P03LogY ^ 2) 4 2 = q11EdgeS001G017082P03LogH4 := by
  have hBridge1 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt2 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge6 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge8 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogH4 = N3.frac (43151843469890561090084852) (384108425455003640748494379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42678713939444848972054931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52569947827301346447769 : Int) * (1 : Int) * (42678713939444848972054931 : Int) = (52569947827301346447769 : Int) * 3879883085404077179277721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH5) = N3.frac (52569947827301346447769) (42678713939444848972054931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42678713939444848972054931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384108425455003640748494379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42678713939444848972054931 + (52569947827301346447769 : Int) * 9) * (384108425455003640748494379 : Int) = (43151843469890561090084852 : Int) * 9 * 42678713939444848972054931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH5)) = N3.frac (43151843469890561090084852) (384108425455003640748494379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384108425455003640748494379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384108425455003640748494379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43151843469890561090084852 : Int) * 384108425455003640748494379 = (43151843469890561090084852 : Int) * 384108425455003640748494379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH5)) = q11EdgeS001G017082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 4 1 q11EdgeS001G017082P03LogH5 q11EdgeS001G017082P03LogH4 q11EdgeS001G017082P03LogH5_exact hBridge32
theorem q11EdgeS001G017082P03LogH3_exact : hsum (q11EdgeS001G017082P03LogY ^ 2) 3 3 = q11EdgeS001G017082P03LogH3 := by
  have hBridge1 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt2 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge6 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge8 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogH3 = N3.frac (1506175214003109651124713685408192210013888421096575) (10432070480188430524137153032396945367931926139011813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P03LogH4 = N3.frac (43151843469890561090084852) (384108425455003640748494379) := rfl
  have hInt19 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384108425455003640748494379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1490295782884061503448164718913849338275989448430259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52569947827301346447769 : Int) * (43151843469890561090084852 : Int) * (1490295782884061503448164718913849338275989448430259 : Int) = (2268490159864021096649852356334695962556996095188 : Int) * 3879883085404077179277721 * 384108425455003640748494379 := rfl
  have hBridge23 : ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH4) = N3.frac (2268490159864021096649852356334695962556996095188) (1490295782884061503448164718913849338275989448430259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1490295782884061503448164718913849338275989448430259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10432070480188430524137153032396945367931926139011813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1490295782884061503448164718913849338275989448430259 + (2268490159864021096649852356334695962556996095188 : Int) * 7) * (10432070480188430524137153032396945367931926139011813 : Int) = (1506175214003109651124713685408192210013888421096575 : Int) * 7 * 1490295782884061503448164718913849338275989448430259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH4)) = N3.frac (1506175214003109651124713685408192210013888421096575) (10432070480188430524137153032396945367931926139011813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10432070480188430524137153032396945367931926139011813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10432070480188430524137153032396945367931926139011813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1506175214003109651124713685408192210013888421096575 : Int) * 10432070480188430524137153032396945367931926139011813 = (1506175214003109651124713685408192210013888421096575 : Int) * 10432070480188430524137153032396945367931926139011813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH4)) = q11EdgeS001G017082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 3 2 q11EdgeS001G017082P03LogH4 q11EdgeS001G017082P03LogH3 q11EdgeS001G017082P03LogH4_exact hBridge32
theorem q11EdgeS001G017082P03LogH2_exact : hsum (q11EdgeS001G017082P03LogY ^ 2) 2 4 = q11EdgeS001G017082P03LogH2 := by
  have hBridge1 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt2 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge6 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge8 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogH2 = N3.frac (40871111563920870390587565314873147603841943630691183800620008193547738174048) (202376069009131404084791728554563043293621646140113268583493913519840133590865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P03LogH3 = N3.frac (1506175214003109651124713685408192210013888421096575) (10432070480188430524137153032396945367931926139011813) := rfl
  have hInt19 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10432070480188430524137153032396945367931926139011813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40475213801826280816958345710912608658724329228022653716698782703968026718173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52569947827301346447769 : Int) * (1506175214003109651124713685408192210013888421096575 : Int) * (40475213801826280816958345710912608658724329228022653716698782703968026718173 : Int) = (79179552418917914725843920792107789023522880533706016784245097915942291175 : Int) * 3879883085404077179277721 * 10432070480188430524137153032396945367931926139011813 := rfl
  have hBridge23 : ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH3) = N3.frac (79179552418917914725843920792107789023522880533706016784245097915942291175) (40475213801826280816958345710912608658724329228022653716698782703968026718173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40475213801826280816958345710912608658724329228022653716698782703968026718173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202376069009131404084791728554563043293621646140113268583493913519840133590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40475213801826280816958345710912608658724329228022653716698782703968026718173 + (79179552418917914725843920792107789023522880533706016784245097915942291175 : Int) * 5) * (202376069009131404084791728554563043293621646140113268583493913519840133590865 : Int) = (40871111563920870390587565314873147603841943630691183800620008193547738174048 : Int) * 5 * 40475213801826280816958345710912608658724329228022653716698782703968026718173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH3)) = N3.frac (40871111563920870390587565314873147603841943630691183800620008193547738174048) (202376069009131404084791728554563043293621646140113268583493913519840133590865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202376069009131404084791728554563043293621646140113268583493913519840133590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202376069009131404084791728554563043293621646140113268583493913519840133590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40871111563920870390587565314873147603841943630691183800620008193547738174048 : Int) * 202376069009131404084791728554563043293621646140113268583493913519840133590865 = (40871111563920870390587565314873147603841943630691183800620008193547738174048 : Int) * 202376069009131404084791728554563043293621646140113268583493913519840133590865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH3)) = q11EdgeS001G017082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 2 3 q11EdgeS001G017082P03LogH3 q11EdgeS001G017082P03LogH2 q11EdgeS001G017082P03LogH3_exact hBridge32
theorem q11EdgeS001G017082P03LogH1_exact : hsum (q11EdgeS001G017082P03LogY ^ 2) 1 5 = q11EdgeS001G017082P03LogH1 := by
  have hBridge1 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt2 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge6 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge8 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogH1 = N3.frac (263880421215591531686077962349930959874950733340607744663231182511847156038846105853434300213337838467) (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P03LogH2 = N3.frac (40871111563920870390587565314873147603841943630691183800620008193547738174048) (202376069009131404084791728554563043293621646140113268583493913519840133590865) := rfl
  have hInt19 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (202376069009131404084791728554563043293621646140113268583493913519840133590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52569947827301346447769 : Int) * (40871111563920870390587565314873147603841943630691183800620008193547738174048 : Int) * (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 : Int) = (2148592202559132896275775472951842411037620338432972272117498924031659430052472890918169843063298912 : Int) * 3879883085404077179277721 * 202376069009131404084791728554563043293621646140113268583493913519840133590865 := rfl
  have hBridge23 : ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH2) = N3.frac (2148592202559132896275775472951842411037620338432972272117498924031659430052472890918169843063298912) (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 + (2148592202559132896275775472951842411037620338432972272117498924031659430052472890918169843063298912 : Int) * 3) * (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 : Int) = (263880421215591531686077962349930959874950733340607744663231182511847156038846105853434300213337838467 : Int) * 3 * 785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH2)) = N3.frac (263880421215591531686077962349930959874950733340607744663231182511847156038846105853434300213337838467) (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263880421215591531686077962349930959874950733340607744663231182511847156038846105853434300213337838467 : Int) * 785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 = (263880421215591531686077962349930959874950733340607744663231182511847156038846105853434300213337838467 : Int) * 785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH2)) = q11EdgeS001G017082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 1 4 q11EdgeS001G017082P03LogH2 q11EdgeS001G017082P03LogH1 q11EdgeS001G017082P03LogH2_exact hBridge32
theorem q11EdgeS001G017082P03LogH0_exact : hsum (q11EdgeS001G017082P03LogY ^ 2) 0 6 = q11EdgeS001G017082P03LogH0 := by
  have hBridge1 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt2 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge6 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge8 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P03LogH0 = N3.frac (3060338868874559473616187901547726736915007275960073741728042480088259412953482586471693767594846056325076547787119739408792588) (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P03LogH1 = N3.frac (263880421215591531686077962349930959874950733340607744663231182511847156038846105853434300213337838467) (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665) := rfl
  have hInt19 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52569947827301346447769 : Int) * (263880421215591531686077962349930959874950733340607744663231182511847156038846105853434300213337838467 : Int) * (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 : Int) = (13872179975949950167249241795982018278863935914411851433354274648501195086396046225228131801960016122253655337705747174530123 : Int) * 3879883085404077179277721 * 785195487039097196369406560630937352391739339006524317173341050763446489826380898887548391110823618665 := rfl
  have hBridge23 : ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH1) = N3.frac (13872179975949950167249241795982018278863935914411851433354274648501195086396046225228131801960016122253655337705747174530123) (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 + (13872179975949950167249241795982018278863935914411851433354274648501195086396046225228131801960016122253655337705747174530123 : Int) * 1) * (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 : Int) = (3060338868874559473616187901547726736915007275960073741728042480088259412953482586471693767594846056325076547787119739408792588 : Int) * 1 * 3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH1)) = N3.frac (3060338868874559473616187901547726736915007275960073741728042480088259412953482586471693767594846056325076547787119739408792588) (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3060338868874559473616187901547726736915007275960073741728042480088259412953482586471693767594846056325076547787119739408792588 : Int) * 3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 = (3060338868874559473616187901547726736915007275960073741728042480088259412953482586471693767594846056325076547787119739408792588 : Int) * 3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P03LogY ^ 2) * q11EdgeS001G017082P03LogH1)) = q11EdgeS001G017082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 0 5 q11EdgeS001G017082P03LogH1 q11EdgeS001G017082P03LogH0 q11EdgeS001G017082P03LogH1_exact hBridge32
theorem q11EdgeS001G017082P03LogP0_exact : (q11EdgeS001G017082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P03LogP0 := by
  have hBridge1 : q11EdgeS001G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P03LogP1_exact : (q11EdgeS001G017082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P03LogP1 := by
  have hBridge1 : q11EdgeS001G017082P03LogP1 = N3.frac (52569947827301346447769) (3879883085404077179277721) := rfl
  have hBridge2 : q11EdgeS001G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt4 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge8 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge10 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52569947827301346447769 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1 * 3879883085404077179277721 := rfl
  have hBridge15 : (q11EdgeS001G017082P03LogP0 * (q11EdgeS001G017082P03LogY ^ 2)) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52569947827301346447769 : Int) * 3879883085404077179277721 = (52569947827301346447769 : Int) * 3879883085404077179277721 := rfl
  have hBridge19 : (q11EdgeS001G017082P03LogP0 * (q11EdgeS001G017082P03LogY ^ 2)) = q11EdgeS001G017082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 0 q11EdgeS001G017082P03LogP0 q11EdgeS001G017082P03LogP1 q11EdgeS001G017082P03LogP0_exact hBridge19
theorem q11EdgeS001G017082P03LogP2_exact : (q11EdgeS001G017082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P03LogP2 := by
  have hBridge1 : q11EdgeS001G017082P03LogP2 = N3.frac (2763599414565185556003227030777508994645077361) (15053492756404661650991562817311609477535246953841) := rfl
  have hBridge2 : q11EdgeS001G017082P03LogP1 = N3.frac (52569947827301346447769) (3879883085404077179277721) := rfl
  have hBridge3 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt4 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge8 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge10 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge9.trans hBridge8
  have hInt11 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15053492756404661650991562817311609477535246953841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52569947827301346447769 : Int) * (52569947827301346447769 : Int) * (15053492756404661650991562817311609477535246953841 : Int) = (2763599414565185556003227030777508994645077361 : Int) * 3879883085404077179277721 * 3879883085404077179277721 := rfl
  have hBridge15 : (q11EdgeS001G017082P03LogP1 * (q11EdgeS001G017082P03LogY ^ 2)) = N3.frac (2763599414565185556003227030777508994645077361) (15053492756404661650991562817311609477535246953841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15053492756404661650991562817311609477535246953841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15053492756404661650991562817311609477535246953841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2763599414565185556003227030777508994645077361 : Int) * 15053492756404661650991562817311609477535246953841 = (2763599414565185556003227030777508994645077361 : Int) * 15053492756404661650991562817311609477535246953841 := rfl
  have hBridge19 : (q11EdgeS001G017082P03LogP1 * (q11EdgeS001G017082P03LogY ^ 2)) = q11EdgeS001G017082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 1 q11EdgeS001G017082P03LogP1 q11EdgeS001G017082P03LogP2 q11EdgeS001G017082P03LogP1_exact hBridge19
theorem q11EdgeS001G017082P03LogP3_exact : (q11EdgeS001G017082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P03LogP3 := by
  have hBridge1 : q11EdgeS001G017082P03LogP3 = N3.frac (145282277039252349436299338318607690772340582819863585052659550857609) (58405791921827245046115938976785871080410287486324175637371980813806676361) := rfl
  have hBridge2 : q11EdgeS001G017082P03LogP2 = N3.frac (2763599414565185556003227030777508994645077361) (15053492756404661650991562817311609477535246953841) := rfl
  have hBridge3 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt4 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge8 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge10 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge9.trans hBridge8
  have hInt11 : (15053492756404661650991562817311609477535246953841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58405791921827245046115938976785871080410287486324175637371980813806676361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2763599414565185556003227030777508994645077361 : Int) * (52569947827301346447769 : Int) * (58405791921827245046115938976785871080410287486324175637371980813806676361 : Int) = (145282277039252349436299338318607690772340582819863585052659550857609 : Int) * 15053492756404661650991562817311609477535246953841 * 3879883085404077179277721 := rfl
  have hBridge15 : (q11EdgeS001G017082P03LogP2 * (q11EdgeS001G017082P03LogY ^ 2)) = N3.frac (145282277039252349436299338318607690772340582819863585052659550857609) (58405791921827245046115938976785871080410287486324175637371980813806676361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58405791921827245046115938976785871080410287486324175637371980813806676361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58405791921827245046115938976785871080410287486324175637371980813806676361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145282277039252349436299338318607690772340582819863585052659550857609 : Int) * 58405791921827245046115938976785871080410287486324175637371980813806676361 = (145282277039252349436299338318607690772340582819863585052659550857609 : Int) * 58405791921827245046115938976785871080410287486324175637371980813806676361 := rfl
  have hBridge19 : (q11EdgeS001G017082P03LogP2 * (q11EdgeS001G017082P03LogY ^ 2)) = q11EdgeS001G017082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 2 q11EdgeS001G017082P03LogP2 q11EdgeS001G017082P03LogP3 q11EdgeS001G017082P03LogP2_exact hBridge19
theorem q11EdgeS001G017082P03LogP4_exact : (q11EdgeS001G017082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P03LogP4 := by
  have hBridge1 : q11EdgeS001G017082P03LogP4 = N3.frac (7637481724185036339062999521446044522330171346283130040186094676746534596422694469674724321) (226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281) := rfl
  have hBridge2 : q11EdgeS001G017082P03LogP3 = N3.frac (145282277039252349436299338318607690772340582819863585052659550857609) (58405791921827245046115938976785871080410287486324175637371980813806676361) := rfl
  have hBridge3 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt4 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge8 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge10 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge9.trans hBridge8
  have hInt11 : (58405791921827245046115938976785871080410287486324175637371980813806676361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145282277039252349436299338318607690772340582819863585052659550857609 : Int) * (52569947827301346447769 : Int) * (226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281 : Int) = (7637481724185036339062999521446044522330171346283130040186094676746534596422694469674724321 : Int) * 58405791921827245046115938976785871080410287486324175637371980813806676361 * 3879883085404077179277721 := rfl
  have hBridge15 : (q11EdgeS001G017082P03LogP3 * (q11EdgeS001G017082P03LogY ^ 2)) = N3.frac (7637481724185036339062999521446044522330171346283130040186094676746534596422694469674724321) (226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7637481724185036339062999521446044522330171346283130040186094676746534596422694469674724321 : Int) * 226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281 = (7637481724185036339062999521446044522330171346283130040186094676746534596422694469674724321 : Int) * 226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281 := rfl
  have hBridge19 : (q11EdgeS001G017082P03LogP3 * (q11EdgeS001G017082P03LogY ^ 2)) = q11EdgeS001G017082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 3 q11EdgeS001G017082P03LogP3 q11EdgeS001G017082P03LogP4 q11EdgeS001G017082P03LogP3_exact hBridge19
theorem q11EdgeS001G017082P03LogP5_exact : (q11EdgeS001G017082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P03LogP5 := by
  have hBridge1 : q11EdgeS001G017082P03LogP5 = N3.frac (401502015772374892426124785025785343294106156593074514116614940186388527687537837636174334208830079934017700489849) (879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601) := rfl
  have hBridge2 : q11EdgeS001G017082P03LogP4 = N3.frac (7637481724185036339062999521446044522330171346283130040186094676746534596422694469674724321) (226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281) := rfl
  have hBridge3 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt4 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge8 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge10 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge9.trans hBridge8
  have hInt11 : (226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7637481724185036339062999521446044522330171346283130040186094676746534596422694469674724321 : Int) * (52569947827301346447769 : Int) * (879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601 : Int) = (401502015772374892426124785025785343294106156593074514116614940186388527687537837636174334208830079934017700489849 : Int) * 226607644167127617999828733226821746722002695239978157914384141634472291436184963603910069584653281 * 3879883085404077179277721 := rfl
  have hBridge15 : (q11EdgeS001G017082P03LogP4 * (q11EdgeS001G017082P03LogY ^ 2)) = N3.frac (401502015772374892426124785025785343294106156593074514116614940186388527687537837636174334208830079934017700489849) (879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (401502015772374892426124785025785343294106156593074514116614940186388527687537837636174334208830079934017700489849 : Int) * 879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601 = (401502015772374892426124785025785343294106156593074514116614940186388527687537837636174334208830079934017700489849 : Int) * 879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601 := rfl
  have hBridge19 : (q11EdgeS001G017082P03LogP4 * (q11EdgeS001G017082P03LogY ^ 2)) = q11EdgeS001G017082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 4 q11EdgeS001G017082P03LogP4 q11EdgeS001G017082P03LogP5 q11EdgeS001G017082P03LogP4_exact hBridge19
theorem q11EdgeS001G017082P03LogP6_exact : (q11EdgeS001G017082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P03LogP6 := by
  have hBridge1 : q11EdgeS001G017082P03LogP6 = N3.frac (21106940021710070408951215585310702552894294144968602371957138663502538113333171672205615188576099236268189680867306833055108767393196881) (3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321) := rfl
  have hBridge2 : q11EdgeS001G017082P03LogP5 = N3.frac (401502015772374892426124785025785343294106156593074514116614940186388527687537837636174334208830079934017700489849) (879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601) := rfl
  have hBridge3 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hInt4 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge8 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge10 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge9.trans hBridge8
  have hInt11 : (879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401502015772374892426124785025785343294106156593074514116614940186388527687537837636174334208830079934017700489849 : Int) * (52569947827301346447769 : Int) * (3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321 : Int) = (21106940021710070408951215585310702552894294144968602371957138663502538113333171672205615188576099236268189680867306833055108767393196881 : Int) * 879211165627304335771699468903822429620820588757766779305826321916236137912579088094218076707903619106153792914693792852601 * 3879883085404077179277721 := rfl
  have hBridge15 : (q11EdgeS001G017082P03LogP5 * (q11EdgeS001G017082P03LogY ^ 2)) = N3.frac (21106940021710070408951215585310702552894294144968602371957138663502538113333171672205615188576099236268189680867306833055108767393196881) (3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21106940021710070408951215585310702552894294144968602371957138663502538113333171672205615188576099236268189680867306833055108767393196881 : Int) * 3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321 = (21106940021710070408951215585310702552894294144968602371957138663502538113333171672205615188576099236268189680867306833055108767393196881 : Int) * 3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321 := rfl
  have hBridge19 : (q11EdgeS001G017082P03LogP5 * (q11EdgeS001G017082P03LogY ^ 2)) = q11EdgeS001G017082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03LogY ^ 2) 5 q11EdgeS001G017082P03LogP5 q11EdgeS001G017082P03LogP6 q11EdgeS001G017082P03LogP5_exact hBridge19
def q11EdgeS001G017082P03LogPositive : QI := ⟨((1267111079547 : Rat) / 1099511627776), ((9899305309 : Rat) / 8589934592)⟩
theorem q11EdgeS001G017082P03LogPositive_exact : logPos q11EdgeS001G017082P03LogArgument q11EdgeS001G017082P03LogK = q11EdgeS001G017082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P03LogArgument q11EdgeS001G017082P03LogK q11EdgeS001G017082P03LogDown q11EdgeS001G017082P03LogUp q11EdgeS001G017082P03LogY q11EdgeS001G017082P03LogH0 q11EdgeS001G017082P03LogP6 q11EdgeS001G017082P03LogPositive
    q11EdgeS001G017082P03LogDown_exact q11EdgeS001G017082P03LogUp_exact q11EdgeS001G017082P03LogY_exact q11EdgeS001G017082P03LogH0_exact q11EdgeS001G017082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P03LogDown = N3.frac (870230255163) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P03LogUp = N3.frac (217557563791) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G017082P03LogY = N3.frac (-229281372613) (1969741882939) := rfl
  have hBridge7 : q11EdgeS001G017082P03LogH0 = N3.frac (3060338868874559473616187901547726736915007275960073741728042480088259412953482586471693767594846056325076547787119739408792588) (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465) := rfl
  have hBridge8 : q11EdgeS001G017082P03LogP6 = N3.frac (21106940021710070408951215585310702552894294144968602371957138663502538113333171672205615188576099236268189680867306833055108767393196881) (3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870230255163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870230255162 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1969741882939 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969741882938 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-229281372613 : Int) * 1 < (0 : Int) * 1969741882939 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229281372612 rfl
  have hBridge16 : q11EdgeS001G017082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082P03LogY) = N3.frac (229281372613) (1969741882939) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-229281372613) (1969741882939))
  have hInt18 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-229281372613 : Int) * (3060338868874559473616187901547726736915007275960073741728042480088259412953482586471693767594846056325076547787119739408792588 : Int) * (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 : Int) = (-701678696516474818626422320803386893369712405351007784888104434388208839587992079744823411705143723458643461408926301573434833697660592444 : Int) * 1969741882939 * 3046466688898609523448938659751744718636143340045661890294688205439758217867086540246465635792886040202822892449413992234262465 := rfl
  have hBridge22 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0) = N3.frac (-701678696516474818626422320803386893369712405351007784888104434388208839587992079744823411705143723458643461408926301573434833697660592444) (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-701678696516474818626422320803386893369712405351007784888104434388208839587992079744823411705143723458643461408926301573434833697660592444 : Int) * (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 : Int) = (-1403357393032949637252844641606773786739424810702015569776208868776417679175984159489646823410287446917286922817852603146869667395321184888 : Int) * 1 * 6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) = N3.frac (-1403357393032949637252844641606773786739424810702015569776208868776417679175984159489646823410287446917286922817852603146869667395321184888) (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6719255465783584416787480998262115172554543297124090156156730849438194276267551680514220893116911415869884759551785078016126714758138059824429452042834342101419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229281372613 : Int) * (21106940021710070408951215585310702552894294144968602371957138663502538113333171672205615188576099236268189680867306833055108767393196881 : Int) * (6719255465783584416787480998262115172554543297124090156156730849438194276267551680514220893116911415869884759551785078016126714758138059824429452042834342101419 : Int) = (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053 : Int) * 1969741882939 * 3411236530015780674303935496605701833394731704022546181550685017602779004492194777475950525108951241151798560432014122026200311140836049737396202321 := rfl
  have hBridge32 : ((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) = N3.frac (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053) (6719255465783584416787480998262115172554543297124090156156730849438194276267551680514220893116911415869884759551785078016126714758138059824429452042834342101419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1969741882939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-229281372613 : Int) * (-229281372613 : Int) * (3879883085404077179277721 : Int) = (52569947827301346447769 : Int) * 1969741882939 * 1969741882939 := rfl
  have hBridge37 : (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) = N3.frac (52569947827301346447769) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082P03LogY ^ 2) = (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogY) := pow_two q11EdgeS001G017082P03LogY
  have hBridge39 : (q11EdgeS001G017082P03LogY ^ 2) = N3.frac (52569947827301346447769) (3879883085404077179277721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3879883085404077179277721 - (52569947827301346447769 : Int) * 1) * (3879883085404077179277721 : Int) = (3827313137576775832829952 : Int) * 1 * 3879883085404077179277721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2)) = N3.frac (3827313137576775832829952) (3879883085404077179277721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6719255465783584416787480998262115172554543297124090156156730849438194276267551680514220893116911415869884759551785078016126714758138059824429452042834342101419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3879883085404077179277721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6628213828316881063233861212427556270398759457189893282459442670686948064545365894162358879219960007953703817842968377890156952899189096092737142947561213001728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3827313137576775832829952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053 : Int) * 3879883085404077179277721 * (6628213828316881063233861212427556270398759457189893282459442670686948064545365894162358879219960007953703817842968377890156952899189096092737142947561213001728 : Int) = (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053 : Int) * 6719255465783584416787480998262115172554543297124090156156730849438194276267551680514220893116911415869884759551785078016126714758138059824429452042834342101419 * (3827313137576775832829952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))) = N3.frac (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053) (6628213828316881063233861212427556270398759457189893282459442670686948064545365894162358879219960007953703817842968377890156952899189096092737142947561213001728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6628213828316881063233861212427556270398759457189893282459442670686948064545365894162358879219960007953703817842968377890156952899189096092737142947561213001728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053 : Int) * (3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864 : Int) = (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053 : Int) * 1 * 6628213828316881063233861212427556270398759457189893282459442670686948064545365894162358879219960007953703817842968377890156952899189096092737142947561213001728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2)))) = N3.frac (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053) (3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G017082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G017082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G017082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((217557563791 : Int) * 1099511627776 - (870230255163 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G017082P03LogUp - q11EdgeS001G017082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870230255163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870230255163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870230255163 : Int) = (1 : Int) * 1099511627776 * (870230255163 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082P03LogUp - q11EdgeS001G017082P03LogDown) / q11EdgeS001G017082P03LogDown) = N3.frac (1) (870230255163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1403357393032949637252844641606773786739424810702015569776208868776417679175984159489646823410287446917286922817852603146869667395321184888 : Int) * 3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864 - (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053 : Int) * 6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635) * (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) = (-895181364517340047821353946542929100012217037656826682353573064823753049011843591986482246453420962042117806250891088839123781849400652923904326935341279944522111 : Int) * 6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 * 3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) = N3.frac (-895181364517340047821353946542929100012217037656826682353573064823753049011843591986482246453420962042117806250891088839123781849400652923904326935341279944522111) (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-895181364517340047821353946542929100012217037656826682353573064823753049011843591986482246453420962042117806250891088839123781849400652923904326935341279944522111 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920) * (365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 : Int) = (420691219372951699521879210418010616626118313990443573866905738096306885064095034542672360541877540321866007945185422010679408921568644589873418018726804932051336519680089445553 : Int) * 3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) + ((q11EdgeS001G017082P03LogK : Rat) * L2.lo)) = N3.frac (420691219372951699521879210418010616626118313990443573866905738096306885064095034542672360541877540321866007945185422010679408921568644589873418018726804932051336519680089445553) (365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1403357393032949637252844641606773786739424810702015569776208868776417679175984159489646823410287446917286922817852603146869667395321184888 : Int) * 3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864 + (4839428179837948962889208951154916081406966997454170359630540331971834264834376957588071951602808869896871521817898534999509378459922718753830420053 : Int) * 6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635) * (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) = (-895181364506160968725928284438655027335049181508776588589453931293006500844988654834714835681392515833915317761429315623724436233551786259661905455019931674199681 : Int) * 6000753032102087850777229909080512696376805746642646614027613195372824214594414034219136226586437143050156017636443002870649271399031584635 * 3314106914158440531616930606213778135199379728594946641229721335343474032272682947081179439609980003976851908921484188945078476449594548046368571473780606500864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) = N3.frac (-895181364506160968725928284438655027335049181508776588589453931293006500844988654834714835681392515833915317761429315623724436233551786259661905455019931674199681) (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870230255163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-895181364506160968725928284438655027335049181508776588589453931293006500844988654834714835681392515833915317761429315623724436233551786259661905455019931674199681 : Int) * 870230255163 + (1 : Int) * 3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920) * (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) = (-895181364501762370236456061641444210372322976843287324226825659675959676991751007725792827074458394875526821847349726284682964760041817578881947042718554633651841 : Int) * 3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 * 870230255163 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) + ((q11EdgeS001G017082P03LogUp - q11EdgeS001G017082P03LogDown) / q11EdgeS001G017082P03LogDown)) = N3.frac (-895181364501762370236456061641444210372322976843287324226825659675959676991751007725792827074458394875526821847349726284682964760041817578881947042718554633651841) (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-895181364501762370236456061641444210372322976843287324226825659675959676991751007725792827074458394875526821847349726284682964760041817578881947042718554633651841 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920) * (365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 : Int) = (420691219374437302624806749468417157236234239828331641648264263593824251355268324847364900175963430593467542684588232714302927388419637157077465333677870826832199461431992331087 : Int) * 3827793485852998814017554850176913746155283586527163370620328142321712507274948803878762252749526904593263954804314238231565640299281702993555700052216600508497920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) + ((q11EdgeS001G017082P03LogUp - q11EdgeS001G017082P03LogDown) / q11EdgeS001G017082P03LogDown)) + ((q11EdgeS001G017082P03LogK : Rat) * L2.hi)) = N3.frac (420691219374437302624806749468417157236234239828331641648264263593824251355268324847364900175963430593467542684588232714302927388419637157077465333677870826832199461431992331087) (365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267111079547 : Int) * 365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 ≤ (420691219372951699521879210418010616626118313990443573866905738096306885064095034542672360541877540321866007945185422010679408921568644589873418018726804932051336519680089445553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129551602020220745737849621998443871522209124041852516101441390371481504247594914672187059457123185767990825932261883725229343830851507025434456599993508125809805057256354480128 rfl
  have hInt115 : (420691219372951699521879210418010616626118313990443573866905738096306885064095034542672360541877540321866007945185422010679408921568644589873418018726804932051336519680089445553 : Int) * 1099511627776 < ((1267111079547 : Int)+1) * 365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235495231576294796675628738194514363851791767312437813890884215242390309266632838383267409532203949756116530597385393938150863259457798451093301049639575266190194942743645519871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) + ((q11EdgeS001G017082P03LogK : Rat) * L2.lo))) = N3.frac (1267111079547) 1099511627776 := root129_rdn_cert (1267111079547 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267111079552 : Int)-1) * 365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 < (420691219374437302624806749468417157236234239828331641648264263593824251355268324847364900175963430593467542684588232714302927388419637157077465333677870826832199461431992331087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302802153563093508374236962012220720103811658993624434562658625552370653996977166727541809822540851452157762704363464035439249877413421516492029758205730457400419876216097472511 rfl
  have hInt119 : (420691219374437302624806749468417157236234239828331641648264263593824251355268324847364900175963430593467542684588232714302927388419637157077465333677870826832199461431992331087 : Int) * 1099511627776 ≤ (1267111079552 : Int) * 365046833596515542413478360192958235374000891354290329992325605613871813514227753055454468989327135524107356529647277663380207090309305476527757649633083392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62244680033422034039241398180737515270189232360665895429666980061501159517250586327912659166786284071949593825283813627940957212895883960035727891427352934599580123783902527488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) + ((q11EdgeS001G017082P03LogUp - q11EdgeS001G017082P03LogDown) / q11EdgeS001G017082P03LogDown)) + ((q11EdgeS001G017082P03LogK : Rat) * L2.hi))) = N3.frac (1267111079552) 1099511627776 := root129_rup_cert (1267111079552 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082P03LogPositive.lo = N3.frac (1267111079547) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G017082P03LogPositive.hi = N3.frac (9899305309) (8589934592) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267111079547 : Int) * 1099511627776 = (1267111079547 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) + ((q11EdgeS001G017082P03LogK : Rat) * L2.lo))) = q11EdgeS001G017082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267111079552 : Int) * 8589934592 = (9899305309 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082P03LogY * q11EdgeS001G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P03LogY) * q11EdgeS001G017082P03LogP6) / ((1 : Rat) - (q11EdgeS001G017082P03LogY ^ 2))))) + ((q11EdgeS001G017082P03LogUp - q11EdgeS001G017082P03LogDown) / q11EdgeS001G017082P03LogDown)) + ((q11EdgeS001G017082P03LogK : Rat) * L2.hi))) = q11EdgeS001G017082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082P03LogValue : QI := ⟨((1267111079547 : Rat) / 1099511627776), ((9899305309 : Rat) / 8589934592)⟩
theorem q11EdgeS001G017082P03LogValue_exact : logI q11EdgeS001G017082P03LogArgument = q11EdgeS001G017082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P03LogArgument q11EdgeS001G017082P03LogK q11EdgeS001G017082P03LogPositive q11EdgeS001G017082P03LogValue q11EdgeS001G017082P03LogK_exact q11EdgeS001G017082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P03LogArgument = N3.frac (310373278693379722478552991942886793737681) (98036992752582882606841006380468001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98036992752582882606841006380468001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98036992752582882606841006380468001562499 rfl
  have hInt7 : (0 : Int) * 98036992752582882606841006380468001562500 < (310373278693379722478552991942886793737681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310373278693379722478552991942886793737680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P03LogPositive.lo = N3.frac (1267111079547) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082P03LogPositive.hi = N3.frac (9899305309) (8589934592) := rfl
  have hBridge11 : q11EdgeS001G017082P03LogValue.lo = N3.frac (1267111079547) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082P03LogValue.hi = N3.frac (9899305309) (8589934592) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1267111079547 : Int) * 1099511627776 = (1267111079547 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082P03LogPositive.lo = q11EdgeS001G017082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9899305309 : Int) * 8589934592 = (9899305309 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS001G017082P03LogPositive.hi = q11EdgeS001G017082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P03AtanMagnitude : Rat := ((556215716549784916791 : Rat) / 31580933431250000000)
def q11EdgeS001G017082P03AtanReduced : Rat := ((31580933431250000000 : Rat) / 556215716549784916791)
def q11EdgeS001G017082P03AtanRatio : Rat := ((31580933431250000000 : Rat) / 556215716549784916791)
def q11EdgeS001G017082P03AtanDown : Rat := ((62428303427 : Rat) / 1099511627776)
def q11EdgeS001G017082P03AtanUp : Rat := ((15607075857 : Rat) / 274877906944)
def q11EdgeS001G017082P03AtanIndex : Nat := 0
theorem q11EdgeS001G017082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P03AtanArgument = q11EdgeS001G017082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P03AtanArgument = N3.frac (556215716549784916791) (31580933431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (31580933431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31580933431249999999 rfl
  have hInt5 : (0 : Int) * 31580933431250000000 ≤ (556215716549784916791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556215716549784916791 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P03AtanMagnitude = N3.frac (556215716549784916791) (31580933431250000000) := rfl
  have hInt8 : (31580933431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31580933431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556215716549784916791 : Int) * 31580933431250000000 = (556215716549784916791 : Int) * 31580933431250000000 := rfl
  have hBridge11 : q11EdgeS001G017082P03AtanArgument = q11EdgeS001G017082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P03AtanMagnitude = q11EdgeS001G017082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P03AtanMagnitude = N3.frac (556215716549784916791) (31580933431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (31580933431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31580933431249999999 rfl
  have hInt5 : (1 : Int) * 31580933431250000000 < (556215716549784916791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524634783118534916790 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (31580933431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 31580933431250000000 * (556215716549784916791 : Int) = (31580933431250000000 : Int) * 1 * (556215716549784916791 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P03AtanMagnitude) = N3.frac (31580933431250000000) (556215716549784916791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P03AtanReduced = N3.frac (31580933431250000000) (556215716549784916791) := rfl
  have hInt14 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (31580933431250000000 : Int) * 556215716549784916791 = (31580933431250000000 : Int) * 556215716549784916791 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P03AtanMagnitude) = q11EdgeS001G017082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P03AtanIndex_exact : atIdx q11EdgeS001G017082P03AtanReduced = q11EdgeS001G017082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P03AtanReduced = N3.frac (31580933431250000000) (556215716549784916791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556215716549784916791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556215716549784916790 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (31580933431250000000 : Int) * 8 < (1 : Int) * 556215716549784916791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303568249099784916790 rfl
  have hBridge13 : q11EdgeS001G017082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P03AtanIndex]
theorem q11EdgeS001G017082P03AtanRatio_exact : (q11EdgeS001G017082P03AtanReduced - (q11EdgeS001G017082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P03AtanReduced * ((q11EdgeS001G017082P03AtanIndex : Rat) / 4)) = q11EdgeS001G017082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P03AtanReduced = N3.frac (31580933431250000000) (556215716549784916791) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((31580933431250000000 : Int) * 1 - (0 : Int) * 556215716549784916791) * (556215716549784916791 : Int) = (31580933431250000000 : Int) * 556215716549784916791 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P03AtanReduced - ((q11EdgeS001G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (31580933431250000000) (556215716549784916791) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31580933431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556215716549784916791 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P03AtanReduced * ((q11EdgeS001G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P03AtanReduced * ((q11EdgeS001G017082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (31580933431250000000 : Int) * 1 * (556215716549784916791 : Int) = (31580933431250000000 : Int) * 556215716549784916791 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P03AtanReduced - ((q11EdgeS001G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P03AtanReduced * ((q11EdgeS001G017082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (31580933431250000000) (556215716549784916791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P03AtanRatio = N3.frac (31580933431250000000) (556215716549784916791) := rfl
  have hInt35 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556215716549784916791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (31580933431250000000 : Int) * 556215716549784916791 = (31580933431250000000 : Int) * 556215716549784916791 := rfl
  have hBridge38 : ((q11EdgeS001G017082P03AtanReduced - ((q11EdgeS001G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P03AtanReduced * ((q11EdgeS001G017082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P03AtanDown_exact : rdn q11EdgeS001G017082P03AtanRatio = q11EdgeS001G017082P03AtanDown := by
  have hBridge1 : q11EdgeS001G017082P03AtanRatio = N3.frac (31580933431250000000) (556215716549784916791) := rfl
  have hInt2 : 0 < (556215716549784916791 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62428303427 : Int) * 556215716549784916791 ≤ (31580933431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42986149383504857243 rfl
  have hInt4 : (31580933431250000000 : Int) * 1099511627776 < ((62428303427 : Int)+1) * 556215716549784916791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513229567166280059547 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P03AtanRatio) = N3.frac (62428303427) 1099511627776 := root129_rdn_cert (62428303427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62428303427 : Int) * 1099511627776 = (62428303427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P03AtanRatio) = q11EdgeS001G017082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P03AtanUp_exact : rup q11EdgeS001G017082P03AtanRatio = q11EdgeS001G017082P03AtanUp := by
  have hBridge1 : q11EdgeS001G017082P03AtanRatio = N3.frac (31580933431250000000) (556215716549784916791) := rfl
  have hInt2 : 0 < (556215716549784916791 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62428303428 : Int)-1) * 556215716549784916791 < (31580933431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42986149383504857242 rfl
  have hInt4 : (31580933431250000000 : Int) * 1099511627776 ≤ (62428303428 : Int) * 556215716549784916791 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 513229567166280059548 rfl
  have hBridge5 : (rup q11EdgeS001G017082P03AtanRatio) = N3.frac (62428303428) 1099511627776 := root129_rup_cert (62428303428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P03AtanUp = N3.frac (15607075857) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62428303428 : Int) * 274877906944 = (15607075857 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P03AtanRatio) = q11EdgeS001G017082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P03AtanH0 : Rat := ((1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G017082P03AtanH1 : Rat := ((351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G017082P03AtanH2 : Rat := ((174516085158521903821347364206258400062758271906652029087486989873268596059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G017082P03AtanH3 : Rat := ((144326830553291710731087184524685740090571934505199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G017082P03AtanH4 : Rat := ((13263108378141958702268975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G017082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P03AtanP1 : Rat := ((3897293068773579944329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G017082P03AtanP2 : Rat := ((15188893263910588133752901153012058739260241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G017082P03AtanP3 : Rat := ((59195568439780452910993314361865321124717065007492003159423123289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G017082P03AtanP4 : Rat := ((230702478582468439110083537208711173685096752191258286793025775045108292477659923378081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G017082P03AtanP5 : Rat := ((899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G017082P03AtanP6 : Rat := ((3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G017082P03AtanH6_exact : hsum (-q11EdgeS001G017082P03AtanDown ^ 2) 6 0 = q11EdgeS001G017082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge8 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (-3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P03AtanH5_exact : hsum (-q11EdgeS001G017082P03AtanDown ^ 2) 5 1 = q11EdgeS001G017082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge8 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (-3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3897293068773579944329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH6)) = q11EdgeS001G017082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P03AtanDown ^ 2) 5 0 q11EdgeS001G017082P03AtanH6 q11EdgeS001G017082P03AtanH5 q11EdgeS001G017082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7d776ee1529c34a3 : q11EdgeS001G017082P03AtanH4 = N3.frac (13263108378141958702268975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanH4_exact : hsum (-q11EdgeS001G017082P03AtanDown ^ 2) 4 2 = q11EdgeS001G017082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge8 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (-3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P03AtanH4 = N3.frac (13263108378141958702268975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d776ee1529c34a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3897293068773579944329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3897293068773579944329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH5) = N3.frac (-3897293068773579944329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3897293068773579944329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263108378141958702268975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH5)) = N3.frac (13263108378141958702268975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263108378141958702268975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263108378141958702268975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH5)) = q11EdgeS001G017082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P03AtanDown ^ 2) 4 1 q11EdgeS001G017082P03AtanH5 q11EdgeS001G017082P03AtanH4 q11EdgeS001G017082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_244232d9b215161a : q11EdgeS001G017082P03AtanH3 = N3.frac (144326830553291710731087184524685740090571934505199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanH3_exact : hsum (-q11EdgeS001G017082P03AtanDown ^ 2) 3 3 = q11EdgeS001G017082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge8 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (-3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P03AtanH3 = N3.frac (144326830553291710731087184524685740090571934505199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_244232d9b215161a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P03AtanH4 = N3.frac (13263108378141958702268975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d776ee1529c34a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3897293068773579944329 : Int) * (13263108378141958702268975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-51690220352525453011087702032325550766483892775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH4) = N3.frac (-51690220352525453011087702032325550766483892775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-51690220352525453011087702032325550766483892775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144326830553291710731087184524685740090571934505199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH4)) = N3.frac (144326830553291710731087184524685740090571934505199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144326830553291710731087184524685740090571934505199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144326830553291710731087184524685740090571934505199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH4)) = q11EdgeS001G017082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P03AtanDown ^ 2) 3 2 q11EdgeS001G017082P03AtanH4 q11EdgeS001G017082P03AtanH3 q11EdgeS001G017082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_79f04898e7bd4418 : q11EdgeS001G017082P03AtanH2 = N3.frac (174516085158521903821347364206258400062758271906652029087486989873268596059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanH2_exact : hsum (-q11EdgeS001G017082P03AtanDown ^ 2) 2 4 = q11EdgeS001G017082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge8 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (-3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P03AtanH2 = N3.frac (174516085158521903821347364206258400062758271906652029087486989873268596059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79f04898e7bd4418
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P03AtanH3 = N3.frac (144326830553291710731087184524685740090571934505199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_244232d9b215161a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3897293068773579944329 : Int) * (144326830553291710731087184524685740090571934505199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-80354850907628961479817673458106600832526776806849553310404810940152353 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH3) = N3.frac (-80354850907628961479817673458106600832526776806849553310404810940152353) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-80354850907628961479817673458106600832526776806849553310404810940152353 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174516085158521903821347364206258400062758271906652029087486989873268596059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH3)) = N3.frac (174516085158521903821347364206258400062758271906652029087486989873268596059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174516085158521903821347364206258400062758271906652029087486989873268596059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174516085158521903821347364206258400062758271906652029087486989873268596059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH3)) = q11EdgeS001G017082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P03AtanDown ^ 2) 2 3 q11EdgeS001G017082P03AtanH3 q11EdgeS001G017082P03AtanH2 q11EdgeS001G017082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02d516dfa39250f4 : q11EdgeS001G017082P03AtanH1 = N3.frac (351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanH1_exact : hsum (-q11EdgeS001G017082P03AtanDown ^ 2) 1 5 = q11EdgeS001G017082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge8 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (-3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P03AtanH1 = N3.frac (351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02d516dfa39250f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P03AtanH2 = N3.frac (174516085158521903821347364206258400062758271906652029087486989873268596059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79f04898e7bd4418
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3897293068773579944329 : Int) * (174516085158521903821347364206258400062758271906652029087486989873268596059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-680140329077807240330544190439167171145806838455391250138529532519548972219507726316585208799411 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH2) = N3.frac (-680140329077807240330544190439167171145806838455391250138529532519548972219507726316585208799411) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-680140329077807240330544190439167171145806838455391250138529532519548972219507726316585208799411 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH2)) = N3.frac (351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH2)) = q11EdgeS001G017082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P03AtanDown ^ 2) 1 4 q11EdgeS001G017082P03AtanH2 q11EdgeS001G017082P03AtanH1 q11EdgeS001G017082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_778185fde2f08169 : q11EdgeS001G017082P03AtanH0 = N3.frac (1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanH0_exact : hsum (-q11EdgeS001G017082P03AtanDown ^ 2) 0 6 = q11EdgeS001G017082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge8 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (-3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P03AtanH0 = N3.frac (1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_778185fde2f08169
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P03AtanH1 = N3.frac (351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02d516dfa39250f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3897293068773579944329 : Int) * (351757720597872356354848037327536931738300439350392315791123335758146705781586183027472159135735629 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1370902926373681467887973038094846323662758425974444322482964640957268258637771256824280681262402855524139568636281797941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH1) = N3.frac (-1370902926373681467887973038094846323662758425974444322482964640957268258637771256824280681262402855524139568636281797941) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1370902926373681467887973038094846323662758425974444322482964640957268258637771256824280681262402855524139568636281797941 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH1)) = N3.frac (1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P03AtanDown ^ 2)) * q11EdgeS001G017082P03AtanH1)) = q11EdgeS001G017082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P03AtanDown ^ 2) 0 5 q11EdgeS001G017082P03AtanH1 q11EdgeS001G017082P03AtanH0 q11EdgeS001G017082P03AtanH1_exact hBridge33
theorem q11EdgeS001G017082P03AtanP0_exact : (q11EdgeS001G017082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_94b4322506f38eab : q11EdgeS001G017082P03AtanP1 = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanP1_exact : (q11EdgeS001G017082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P03AtanP1 = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94b4322506f38eab
  have hBridge2 : q11EdgeS001G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge10 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3897293068773579944329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P03AtanP0 * (q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3897293068773579944329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3897293068773579944329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P03AtanP0 * (q11EdgeS001G017082P03AtanDown ^ 2)) = q11EdgeS001G017082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03AtanDown ^ 2) 0 q11EdgeS001G017082P03AtanP0 q11EdgeS001G017082P03AtanP1 q11EdgeS001G017082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c7b9f4cfabe0b58 : q11EdgeS001G017082P03AtanP2 = N3.frac (15188893263910588133752901153012058739260241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanP2_exact : (q11EdgeS001G017082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P03AtanP2 = N3.frac (15188893263910588133752901153012058739260241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c7b9f4cfabe0b58
  have hBridge2 : q11EdgeS001G017082P03AtanP1 = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94b4322506f38eab
  have hBridge3 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge10 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3897293068773579944329 : Int) * (3897293068773579944329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15188893263910588133752901153012058739260241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P03AtanP1 * (q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (15188893263910588133752901153012058739260241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15188893263910588133752901153012058739260241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15188893263910588133752901153012058739260241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P03AtanP1 * (q11EdgeS001G017082P03AtanDown ^ 2)) = q11EdgeS001G017082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03AtanDown ^ 2) 1 q11EdgeS001G017082P03AtanP1 q11EdgeS001G017082P03AtanP2 q11EdgeS001G017082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b256ee3ca12c3e4 : q11EdgeS001G017082P03AtanP3 = N3.frac (59195568439780452910993314361865321124717065007492003159423123289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanP3_exact : (q11EdgeS001G017082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P03AtanP3 = N3.frac (59195568439780452910993314361865321124717065007492003159423123289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b256ee3ca12c3e4
  have hBridge2 : q11EdgeS001G017082P03AtanP2 = N3.frac (15188893263910588133752901153012058739260241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c7b9f4cfabe0b58
  have hBridge3 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge10 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15188893263910588133752901153012058739260241 : Int) * (3897293068773579944329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (59195568439780452910993314361865321124717065007492003159423123289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P03AtanP2 * (q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (59195568439780452910993314361865321124717065007492003159423123289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59195568439780452910993314361865321124717065007492003159423123289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (59195568439780452910993314361865321124717065007492003159423123289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P03AtanP2 * (q11EdgeS001G017082P03AtanDown ^ 2)) = q11EdgeS001G017082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03AtanDown ^ 2) 2 q11EdgeS001G017082P03AtanP2 q11EdgeS001G017082P03AtanP3 q11EdgeS001G017082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33b2769b288b6e0f : q11EdgeS001G017082P03AtanP4 = N3.frac (230702478582468439110083537208711173685096752191258286793025775045108292477659923378081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanP4_exact : (q11EdgeS001G017082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P03AtanP4 = N3.frac (230702478582468439110083537208711173685096752191258286793025775045108292477659923378081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33b2769b288b6e0f
  have hBridge2 : q11EdgeS001G017082P03AtanP3 = N3.frac (59195568439780452910993314361865321124717065007492003159423123289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b256ee3ca12c3e4
  have hBridge3 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge10 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59195568439780452910993314361865321124717065007492003159423123289 : Int) * (3897293068773579944329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (230702478582468439110083537208711173685096752191258286793025775045108292477659923378081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P03AtanP3 * (q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (230702478582468439110083537208711173685096752191258286793025775045108292477659923378081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230702478582468439110083537208711173685096752191258286793025775045108292477659923378081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (230702478582468439110083537208711173685096752191258286793025775045108292477659923378081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P03AtanP3 * (q11EdgeS001G017082P03AtanDown ^ 2)) = q11EdgeS001G017082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03AtanDown ^ 2) 3 q11EdgeS001G017082P03AtanP3 q11EdgeS001G017082P03AtanP4 q11EdgeS001G017082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_449f91de860a5e11 : q11EdgeS001G017082P03AtanP5 = N3.frac (899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanP5_exact : (q11EdgeS001G017082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P03AtanP5 = N3.frac (899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_449f91de860a5e11
  have hBridge2 : q11EdgeS001G017082P03AtanP4 = N3.frac (230702478582468439110083537208711173685096752191258286793025775045108292477659923378081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33b2769b288b6e0f
  have hBridge3 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge10 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230702478582468439110083537208711173685096752191258286793025775045108292477659923378081 : Int) * (3897293068773579944329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P03AtanP4 * (q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P03AtanP4 * (q11EdgeS001G017082P03AtanDown ^ 2)) = q11EdgeS001G017082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03AtanDown ^ 2) 4 q11EdgeS001G017082P03AtanP4 q11EdgeS001G017082P03AtanP5 q11EdgeS001G017082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d20360bb1ad29907 : q11EdgeS001G017082P03AtanP6 = N3.frac (3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanP6_exact : (q11EdgeS001G017082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P03AtanP6 = N3.frac (3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d20360bb1ad29907
  have hBridge2 : q11EdgeS001G017082P03AtanP5 = N3.frac (899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_449f91de860a5e11
  have hBridge3 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62428303427 : Int) * (62428303427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3897293068773579944329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P03AtanDown ^ 2) = (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanDown) := pow_two q11EdgeS001G017082P03AtanDown
  have hBridge10 : (q11EdgeS001G017082P03AtanDown ^ 2) = N3.frac (3897293068773579944329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (899115170728339524610896908426608075433525777017462126653107598086436730587357514601450637445518305598852649 : Int) * (3897293068773579944329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P03AtanP5 * (q11EdgeS001G017082P03AtanDown ^ 2)) = N3.frac (3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P03AtanP5 * (q11EdgeS001G017082P03AtanDown ^ 2)) = q11EdgeS001G017082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P03AtanDown ^ 2) 5 q11EdgeS001G017082P03AtanP5 q11EdgeS001G017082P03AtanP6 q11EdgeS001G017082P03AtanP5_exact hBridge19
def q11EdgeS001G017082P03AtanSeries : QI := ⟨((1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Rat) / (6435 * 2 ^ 520)), ((1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G017082P03AtanShifted : QI := ⟨((1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Rat) / (6435 * 2 ^ 520)), ((1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G017082P03AtanPositive : QI := ⟨((637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151 : Rat) / (122737884521484375 * 2 ^ 520)), ((637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G017082P03AtanValue : QI := ⟨((1664747478021 : Rat) / 1099511627776), ((1664747478023 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_164a546f1eb77ef4 : q11EdgeS001G017082P03AtanSeries.lo = N3.frac (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d72286bd48ac0853 : q11EdgeS001G017082P03AtanSeries.hi = N3.frac (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanSeries_exact : atser q11EdgeS001G017082P03AtanRatio = q11EdgeS001G017082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P03AtanRatio q11EdgeS001G017082P03AtanDown q11EdgeS001G017082P03AtanUp q11EdgeS001G017082P03AtanH0 q11EdgeS001G017082P03AtanP6 q11EdgeS001G017082P03AtanSeries
    q11EdgeS001G017082P03AtanDown_exact q11EdgeS001G017082P03AtanUp_exact q11EdgeS001G017082P03AtanH0_exact q11EdgeS001G017082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P03AtanDown = N3.frac (62428303427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P03AtanUp = N3.frac (15607075857) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G017082P03AtanH0 = N3.frac (1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_778185fde2f08169
  have hBridge7 : q11EdgeS001G017082P03AtanP6 = N3.frac (3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d20360bb1ad29907
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62428303427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62428303427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (62428303427 : Int) * (1276842786726646070411792017103396031469541609024491194528693416846663304639698620084850169192405823705247930557873727423179 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (79711128918347308989704558882547181084728184276782737766326954884760890314553642364490222848175798306393087221130766439525709444934433 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanH0) = N3.frac (79711128918347308989704558882547181084728184276782737766326954884760890314553642364490222848175798306393087221130766439525709444934433) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62428303427 : Int) * (3504115322908731604133852138304758394947314791545637564283049102277576857761244643071691149677209708815259631316847973219694177521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (218755974621746380810572568812442226477696471485496316181231407069724524854632200498857848406079320808629344951632336849389038246426190664467 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanP6) = N3.frac (218755974621746380810572568812442226477696471485496316181231407069724524854632200498857848406079320808629344951632336849389038246426190664467) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (218755974621746380810572568812442226477696471485496316181231407069724524854632200498857848406079320808629344951632336849389038246426190664467 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (218755974621746380810572568812442226477696471485496316181231407069724524854632200498857848406079320808629344951632336849389038246426190664467 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanP6) / (13 : Rat)) = N3.frac (218755974621746380810572568812442226477696471485496316181231407069724524854632200498857848406079320808629344951632336849389038246426190664467) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((79711128918347308989704558882547181084728184276782737766326954884760890314553642364490222848175798306393087221130766439525709444934433 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (218755974621746380810572568812442226477696471485496316181231407069724524854632200498857848406079320808629344951632336849389038246426190664467 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanH0) - ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanP6) / (13 : Rat))) = N3.frac (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((79711128918347308989704558882547181084728184276782737766326954884760890314553642364490222848175798306393087221130766439525709444934433 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (218755974621746380810572568812442226477696471485496316181231407069724524854632200498857848406079320808629344951632336849389038246426190664467 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1252742944180265178658686121039580803761037099052899626530821997304566521919712799432772466539171414198865004859405967900580110561924895351640316596111060967869 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanH0) + ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanP6) / (13 : Rat))) = N3.frac (1252742944180265178658686121039580803761037099052899626530821997304566521919712799432772466539171414198865004859405967900580110561924895351640316596111060967869) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15607075857 : Int) * 1099511627776 - (62428303427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G017082P03AtanUp - q11EdgeS001G017082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1252742944180265178658686121039580803761037099052899626530821997304566521919712799432772466539171414198865004859405967900580110561924895351640316596111060967869 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanH0) + ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P03AtanUp - q11EdgeS001G017082P03AtanDown)) = N3.frac (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P03AtanSeries.lo = N3.frac (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_164a546f1eb77ef4
  have hBridge52 : q11EdgeS001G017082P03AtanSeries.hi = N3.frac (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d72286bd48ac0853
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanH0) - ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanP6) / (13 : Rat))) = q11EdgeS001G017082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanH0) + ((q11EdgeS001G017082P03AtanDown * q11EdgeS001G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P03AtanUp - q11EdgeS001G017082P03AtanDown)) = q11EdgeS001G017082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5e4865539f0bbf2b : q11EdgeS001G017082P03AtanShifted.lo = N3.frac (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff8ee7fece766152 : q11EdgeS001G017082P03AtanShifted.hi = N3.frac (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanShifted_exact : atanS q11EdgeS001G017082P03AtanReduced = q11EdgeS001G017082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P03AtanReduced q11EdgeS001G017082P03AtanRatio q11EdgeS001G017082P03AtanIndex q11EdgeS001G017082P03AtanSeries q11EdgeS001G017082P03AtanShifted
    q11EdgeS001G017082P03AtanIndex_exact q11EdgeS001G017082P03AtanRatio_exact q11EdgeS001G017082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P03AtanSeries.lo = N3.frac (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_164a546f1eb77ef4
  have hBridge5 : q11EdgeS001G017082P03AtanSeries.hi = N3.frac (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d72286bd48ac0853
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P03AtanSeries.lo) = N3.frac (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P03AtanSeries.hi) = N3.frac (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P03AtanShifted.lo = N3.frac (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e4865539f0bbf2b
  have hBridge17 : q11EdgeS001G017082P03AtanShifted.hi = N3.frac (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff8ee7fece766152
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P03AtanSeries.lo) = q11EdgeS001G017082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P03AtanSeries.hi) = q11EdgeS001G017082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cb5f998922bd755d : q11EdgeS001G017082P03AtanPositive.lo = N3.frac (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46257496d872c358 : q11EdgeS001G017082P03AtanPositive.hi = N3.frac (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P03AtanPositive_exact : atanP q11EdgeS001G017082P03AtanMagnitude = q11EdgeS001G017082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P03AtanMagnitude q11EdgeS001G017082P03AtanReduced q11EdgeS001G017082P03AtanShifted q11EdgeS001G017082P03AtanPositive
    q11EdgeS001G017082P03AtanReduced_exact q11EdgeS001G017082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P03AtanMagnitude = N3.frac (556215716549784916791) (31580933431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31580933431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31580933431249999999 rfl
  have hInt7 : (1 : Int) * 31580933431250000000 < (556215716549784916791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524634783118534916790 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P03AtanShifted.lo = N3.frac (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e4865539f0bbf2b
  have hBridge24 : q11EdgeS001G017082P03AtanShifted.hi = N3.frac (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff8ee7fece766152
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1252742944200353630579969531048521381934756124230391855578871086660345196954902066572077658304645583972078575693819454202346362180257103075136536712057038250429 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P03AtanShifted.hi) = N3.frac (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1252742944180264962090271245510663801294193974735095413611315226663213502500619800405492860453292920329595082840878367357528608445911414456492452634182303145539 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P03AtanShifted.lo) = N3.frac (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P03AtanPositive.lo = N3.frac (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb5f998922bd755d
  have hBridge46 : q11EdgeS001G017082P03AtanPositive.hi = N3.frac (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46257496d872c358
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P03AtanShifted.hi) = q11EdgeS001G017082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P03AtanShifted.lo) = q11EdgeS001G017082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P03AtanValue_exact : atanI q11EdgeS001G017082P03AtanArgument = q11EdgeS001G017082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P03AtanArgument q11EdgeS001G017082P03AtanMagnitude q11EdgeS001G017082P03AtanPositive q11EdgeS001G017082P03AtanValue
    q11EdgeS001G017082P03AtanMagnitude_exact q11EdgeS001G017082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P03AtanArgument = N3.frac (556215716549784916791) (31580933431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31580933431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31580933431249999999 rfl
  have hInt7 : (0 : Int) * 31580933431250000000 ≤ (556215716549784916791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556215716549784916791 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P03AtanPositive.lo = N3.frac (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb5f998922bd755d
  have hBridge10 : q11EdgeS001G017082P03AtanPositive.hi = N3.frac (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46257496d872c358
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1664747478021 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 301939234524290694880583954387009037010547620798891236954021206861483510800409467779377076471948354412172452203517206234712381972611375561702892679546594148587535535676850176 rfl
  have hInt13 : (637859338251439407551284705031221201352225920958933408558941690725893962511279140839856480990875929987554240540418657258787374668222810732187643571793916345184831433788156151 : Int) * 1099511627776 < ((1664747478021 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119346136711942763790113559594702973879734210526851201452478392212488908796872147434099784410395510613146664043699774904173878944844074524260488821206097051412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P03AtanPositive.lo) = N3.frac (1664747478021) 1099511627776 := root129_rdn_cert (1664747478021 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1664747478023 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 301943778609175446763614947831324179260608489070705944096395563389649690541558258931181583861462054628447410804911928684867973644250322961939541405598219363696921888300204031 rfl
  have hInt17 : (637859338251822568497179627629014947622030560367054867668255234053000192679200506521814340484403579969644335508681944555044679968818211292992321231015950353444123744123950857 : Int) * 1099511627776 ≤ (1664747478023 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 119341592627058011907082566150387831629673342255036494310104035684322729055723356282295277020881810396871705442305052454018287273205127124023840095154471836303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G017082P03AtanPositive.hi) = N3.frac (1664747478023) 1099511627776 := root129_rup_cert (1664747478023 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P03AtanValue.lo = N3.frac (1664747478021) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082P03AtanValue.hi = N3.frac (1664747478023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664747478021 : Int) * 1099511627776 = (1664747478021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P03AtanPositive.lo) = q11EdgeS001G017082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664747478023 : Int) * 1099511627776 = (1664747478023 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P03AtanPositive.hi) = q11EdgeS001G017082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P03 : EV := ⟨⟨((-659828004945 : Rat) / 1099511627776), ((-659828004939 : Rat) / 1099511627776)⟩, ⟨((1267111079547 : Rat) / 2199023255552), ((9899305309 : Rat) / 17179869184)⟩, ⟨((1664747478021 : Rat) / 1099511627776), ((1664747478023 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082P03AtU_exact : edge q11EdgeS001G017082P03U q11EdgeS001G017082Y = q11EdgeS001G017082P03 := by
  refine q11Edge082_exact q11EdgeS001G017082P03U q11EdgeS001G017082Y q11EdgeS001G017082P03LogArgument q11EdgeS001G017082P03AtanArgument q11EdgeS001G017082P03LogValue q11EdgeS001G017082P03AtanValue q11EdgeS001G017082P03
    q11EdgeS001G017082P03LogArgument_exact q11EdgeS001G017082P03AtanArgument_exact q11EdgeS001G017082P03LogValue_exact q11EdgeS001G017082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P03U = N3.frac (556215716549784916791) (313108595782011201250) := rfl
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
  have hInt17 : 0 < (313108595782011201250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313108595782011201249 rfl
  have hInt18 : (0 : Int) * 313108595782011201250 ≤ (556215716549784916791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556215716549784916791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P03LogValue.lo = N3.frac (1267111079547) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082P03LogValue.hi = N3.frac (9899305309) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1267111079547 : Int) * (2199023255552 : Int) = (1267111079547 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.lo) = N3.frac (1267111079547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (9899305309 : Int) * (17179869184 : Int) = (9899305309 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.hi) = N3.frac (9899305309) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P03AtanValue.lo = N3.frac (1664747478021) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082P03AtanValue.hi = N3.frac (1664747478023) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1267111079547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931912176005 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.lo) - (1 : Rat)) = N3.frac (-931912176005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313108595782011201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137706616727574697418181050368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556215716549784916791 : Int) * (-931912176005 : Int) * (137706616727574697418181050368000 : Int) = (-103668839747618070544285734359991 : Int) * 313108595782011201250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.lo) - (1 : Rat))) = N3.frac (-103668839747618070544285734359991) (137706616727574697418181050368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1664747478021 : Int) * (4303331772736709294318157824 : Int) = (657178491040281543619453125 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P03AtanValue.lo) = N3.frac (657178491040281543619453125) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137706616727574697418181050368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137706616727574697418181050368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-103668839747618070544285734359991 : Int) * 4303331772736709294318157824 + (657178491040281543619453125 : Int) * 137706616727574697418181050368000) * (137706616727574697418181050368000 : Int) = (-82639128034329061148463234359991 : Int) * 137706616727574697418181050368000 * 4303331772736709294318157824 := rfl
  have hBridge57 : ((q11EdgeS001G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P03AtanValue.lo)) = N3.frac (-82639128034329061148463234359991) (137706616727574697418181050368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((9899305309 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-7280563875 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.hi) - (1 : Rat)) = N3.frac (-7280563875) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313108595782011201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3310255209797468687937044480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556215716549784916791 : Int) * (-7280563875 : Int) * (3310255209797468687937044480 : Int) = (-2492039416996679202589806477 : Int) * 313108595782011201250 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS001G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2492039416996679202589806477) (3310255209797468687937044480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1664747478023 : Int) * (4303331772736709294318157824 : Int) = (657178491041071066955234375 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P03AtanValue.hi) = N3.frac (657178491041071066955234375) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3310255209797468687937044480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43033317727367092943181578240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2492039416996679202589806477 : Int) * 4303331772736709294318157824 + (657178491041071066955234375 : Int) * 3310255209797468687937044480) * (43033317727367092943181578240 : Int) = (-25824727510546118964115140451 : Int) * 3310255209797468687937044480 * 4303331772736709294318157824 := rfl
  have hBridge77 : ((q11EdgeS001G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P03AtanValue.hi)) = N3.frac (-25824727510546118964115140451) (43033317727367092943181578240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137706616727574697418181050368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-659828004945 : Int) * 137706616727574697418181050368000 ≤ (-82639128034329061148463234359991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66955934531794023078520091049984 rfl
  have hInt80 : (-82639128034329061148463234359991 : Int) * 1099511627776 < ((-659828004945 : Int)+1) * 137706616727574697418181050368000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70750682195780674339660959318015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P03AtanValue.lo))) = N3.frac (-659828004945) 1099511627776 := root129_rdn_cert (-659828004945 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43033317727367092943181578240 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-659828004939 : Int)-1) * 43033317727367092943181578240 < (-25824727510546118964115140451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5552306753472537493843738623 rfl
  have hInt84 : (-25824727510546118964115140451 : Int) * 1099511627776 ≤ (-659828004939 : Int) * 43033317727367092943181578240 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37481010973894555449337839616 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P03AtanValue.hi))) = N3.frac (-659828004939) 1099511627776 := root129_rup_cert (-659828004939 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P03.g.lo = N3.frac (-659828004945) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-659828004945 : Int) * 1099511627776 = (-659828004945 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P03AtanValue.lo))) = q11EdgeS001G017082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P03.g.hi = N3.frac (-659828004939) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-659828004939 : Int) * 1099511627776 = (-659828004939 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P03AtanValue.hi))) = q11EdgeS001G017082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P03.l.lo = N3.frac (1267111079547) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1267111079547 : Int) * 2199023255552 = (1267111079547 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.lo) = q11EdgeS001G017082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P03.l.hi = N3.frac (9899305309) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (9899305309 : Int) * 17179869184 = (9899305309 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P03LogValue.hi) = q11EdgeS001G017082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P03.a.lo = N3.frac (1664747478021) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1664747478021 : Int) * 1099511627776 = (1664747478021 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082P03AtanValue.lo = q11EdgeS001G017082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P03.a.hi = N3.frac (1664747478023) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1664747478023 : Int) * 1099511627776 = (1664747478023 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082P03AtanValue.hi = q11EdgeS001G017082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P03_exact : edge (q11EdgeS001G017082X - pinnedEdge 3) q11EdgeS001G017082Y = q11EdgeS001G017082P03 := by
  rw [q11EdgeS001G017082P03U_exact]
  exact q11EdgeS001G017082P03AtU_exact

end Li2Lean.P0.Q11Data
end
