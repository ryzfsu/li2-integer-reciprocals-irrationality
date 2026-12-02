/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082P03U : Rat := ((2214496769636039613399 : Rat) / 1265806540717183161250)
def q11EdgeS003G012082P03LogArgument : Rat := ((5007609792947179968949641855474749380333201 : Rat) / 1602266198522401872290600836780543501562500)
def q11EdgeS003G012082P03AtanArgument : Rat := ((2214496769636039613399 : Rat) / 321891053337500000000)
theorem q11EdgeS003G012082P03U_exact : q11EdgeS003G012082X - pinnedEdge 3 = q11EdgeS003G012082P03U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265806540717183161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (20 : Int) * 5063226162868732645000) * (1265806540717183161250 : Int) = (2214496769636039613399 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 3) = N3.frac (2214496769636039613399) (1265806540717183161250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P03U = N3.frac (2214496769636039613399) (1265806540717183161250) := rfl
  have hInt9 : (1265806540717183161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1265806540717183161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2214496769636039613399 : Int) * 1265806540717183161250 = (2214496769636039613399 : Int) * 1265806540717183161250 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 3) = q11EdgeS003G012082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P03LogArgument_exact : q11EdgeS003G012082P03U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P03LogArgument := by
  have hBridge1 : q11EdgeS003G012082P03U = N3.frac (2214496769636039613399) (1265806540717183161250) := rfl
  have hInt2 : (1265806540717183161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265806540717183161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1602266198522401872290600836780543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2214496769636039613399 : Int) * (2214496769636039613399 : Int) * (1602266198522401872290600836780543501562500 : Int) = (4903995942728454699060735605474749380333201 : Int) * 1265806540717183161250 * 1265806540717183161250 := rfl
  have hBridge6 : (q11EdgeS003G012082P03U * q11EdgeS003G012082P03U) = N3.frac (4903995942728454699060735605474749380333201) (1602266198522401872290600836780543501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03U ^ 2) = (q11EdgeS003G012082P03U * q11EdgeS003G012082P03U) := pow_two q11EdgeS003G012082P03U
  have hBridge8 : (q11EdgeS003G012082P03U ^ 2) = N3.frac (4903995942728454699060735605474749380333201) (1602266198522401872290600836780543501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (1602266198522401872290600836780543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1602266198522401872290600836780543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4903995942728454699060735605474749380333201 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 1602266198522401872290600836780543501562500) * (1602266198522401872290600836780543501562500 : Int) = (5007609792947179968949641855474749380333201 : Int) * 1602266198522401872290600836780543501562500 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P03U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (5007609792947179968949641855474749380333201) (1602266198522401872290600836780543501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P03LogArgument = N3.frac (5007609792947179968949641855474749380333201) (1602266198522401872290600836780543501562500) := rfl
  have hInt23 : (1602266198522401872290600836780543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1602266198522401872290600836780543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5007609792947179968949641855474749380333201 : Int) * 1602266198522401872290600836780543501562500 = (5007609792947179968949641855474749380333201 : Int) * 1602266198522401872290600836780543501562500 := rfl
  have hBridge26 : ((q11EdgeS003G012082P03U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P03AtanArgument_exact : q11EdgeS003G012082P03U / q11EdgeS003G012082Y = q11EdgeS003G012082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P03U = N3.frac (2214496769636039613399) (1265806540717183161250) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (1265806540717183161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321891053337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2214496769636039613399 : Int) * 1012645232573746529 * (321891053337500000000 : Int) = (2214496769636039613399 : Int) * 1265806540717183161250 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P03U / q11EdgeS003G012082Y) = N3.frac (2214496769636039613399) (321891053337500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P03AtanArgument = N3.frac (2214496769636039613399) (321891053337500000000) := rfl
  have hInt10 : (321891053337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (321891053337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2214496769636039613399 : Int) * 321891053337500000000 = (2214496769636039613399 : Int) * 321891053337500000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P03U / q11EdgeS003G012082Y) = q11EdgeS003G012082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P03LogK : Int := 2
def q11EdgeS003G012082P03LogDown : Rat := ((859084027327 : Rat) / 1099511627776)
def q11EdgeS003G012082P03LogUp : Rat := ((13423187927 : Rat) / 17179869184)
def q11EdgeS003G012082P03LogY : Rat := ((-240427600449 : Rat) / 1958595655103)
theorem q11EdgeS003G012082P03LogK_exact : logRed q11EdgeS003G012082P03LogArgument = q11EdgeS003G012082P03LogK := by
  have hBridge1 : q11EdgeS003G012082P03LogArgument = N3.frac (5007609792947179968949641855474749380333201) (1602266198522401872290600836780543501562500) := rfl
  have hInt2 : (1602266198522401872290600836780543501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-659750287968937133257567251679884862030699 : Int) * 5007609792947179968949641855474749380333201 + (2061937027679723836875658535012716262132231 : Int) * 1602266198522401872290600836780543501562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P03LogArgument.num = (5007609792947179968949641855474749380333201 : Int) ∧ q11EdgeS003G012082P03LogArgument.den = (1602266198522401872290600836780543501562500 : Nat) := N3.canonical hInt2 (-659750287968937133257567251679884862030699) (2061937027679723836875658535012716262132231) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5007609792947179968949641855474749380333201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5007609792947179968949641855474749380333201 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5007609792947179968949641855474749380333201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1602266198522401872290600836780543501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1602266198522401872290600836780543501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1602266198522401872290600836780543501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1602266198522401872290600836780543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3204532397044803744581201673561087003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5007609792947179968949641855474749380333201 : Int) * 1 * (3204532397044803744581201673561087003125000 : Int) = (5007609792947179968949641855474749380333201 : Int) * 1602266198522401872290600836780543501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P03LogArgument / pow2z (1 : Int)) = N3.frac (5007609792947179968949641855474749380333201) (3204532397044803744581201673561087003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3204532397044803744581201673561087003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3204532397044803744581201673561087003124999 rfl
  have hInt41 : (4 : Int) * 3204532397044803744581201673561087003125000 < (5007609792947179968949641855474749380333201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2204699790662324928524118872179900128499602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G012082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5007609792947179968949641855474749380333201 : Int) - (Nat.log2 1602266198522401872290600836780543501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G012082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G012082P03LogDown_exact : rdn (q11EdgeS003G012082P03LogArgument / pow2z q11EdgeS003G012082P03LogK) = q11EdgeS003G012082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogArgument = N3.frac (5007609792947179968949641855474749380333201) (1602266198522401872290600836780543501562500) := rfl
  have hInt10 : (1602266198522401872290600836780543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5007609792947179968949641855474749380333201 : Int) * 1 * (6409064794089607489162403347122174006250000 : Int) = (5007609792947179968949641855474749380333201 : Int) * 1602266198522401872290600836780543501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P03LogArgument / pow2z q11EdgeS003G012082P03LogK) = N3.frac (5007609792947179968949641855474749380333201) (6409064794089607489162403347122174006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6409064794089607489162403347122174006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (859084027327 : Int) * 6409064794089607489162403347122174006250000 ≤ (5007609792947179968949641855474749380333201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4202183742343880085160627642881083972840976 rfl
  have hInt18 : (5007609792947179968949641855474749380333201 : Int) * 1099511627776 < ((859084027327 : Int)+1) * 6409064794089607489162403347122174006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2206881051745727404001775704241090033409023 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P03LogArgument / pow2z q11EdgeS003G012082P03LogK)) = N3.frac (859084027327) 1099511627776 := root129_rdn_cert (859084027327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P03LogDown = N3.frac (859084027327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (859084027327 : Int) * 1099511627776 = (859084027327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P03LogArgument / pow2z q11EdgeS003G012082P03LogK)) = q11EdgeS003G012082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P03LogUp_exact : rup (q11EdgeS003G012082P03LogArgument / pow2z q11EdgeS003G012082P03LogK) = q11EdgeS003G012082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogArgument = N3.frac (5007609792947179968949641855474749380333201) (1602266198522401872290600836780543501562500) := rfl
  have hInt10 : (1602266198522401872290600836780543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5007609792947179968949641855474749380333201 : Int) * 1 * (6409064794089607489162403347122174006250000 : Int) = (5007609792947179968949641855474749380333201 : Int) * 1602266198522401872290600836780543501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P03LogArgument / pow2z q11EdgeS003G012082P03LogK) = N3.frac (5007609792947179968949641855474749380333201) (6409064794089607489162403347122174006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6409064794089607489162403347122174006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((859084027328 : Int)-1) * 6409064794089607489162403347122174006250000 < (5007609792947179968949641855474749380333201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4202183742343880085160627642881083972840975 rfl
  have hInt18 : (5007609792947179968949641855474749380333201 : Int) * 1099511627776 ≤ (859084027328 : Int) * 6409064794089607489162403347122174006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2206881051745727404001775704241090033409024 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P03LogArgument / pow2z q11EdgeS003G012082P03LogK)) = N3.frac (859084027328) 1099511627776 := root129_rup_cert (859084027328 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P03LogUp = N3.frac (13423187927) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (859084027328 : Int) * 17179869184 = (13423187927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P03LogArgument / pow2z q11EdgeS003G012082P03LogK)) = q11EdgeS003G012082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P03LogY_exact : logCoordinate q11EdgeS003G012082P03LogDown = q11EdgeS003G012082P03LogY := by
  have hBridge1 : q11EdgeS003G012082P03LogDown = N3.frac (859084027327) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((859084027327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-240427600449 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P03LogDown - (1 : Rat)) = N3.frac (-240427600449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((859084027327 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1958595655103 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P03LogDown + (1 : Rat)) = N3.frac (1958595655103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-240427600449 : Int) * 1099511627776 * (1958595655103 : Int) = (-240427600449 : Int) * 1099511627776 * (1958595655103 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P03LogDown - (1 : Rat)) / (q11EdgeS003G012082P03LogDown + (1 : Rat))) = N3.frac (-240427600449) (1958595655103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P03LogDown = ((q11EdgeS003G012082P03LogDown - (1 : Rat)) / (q11EdgeS003G012082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P03LogDown = N3.frac (-240427600449) (1958595655103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt23 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-240427600449 : Int) * 1958595655103 = (-240427600449 : Int) * 1958595655103 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P03LogDown = q11EdgeS003G012082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P03LogH0 : Rat := ((321443322626111149697153483919213454652123530121812540269371479215027931474465901437303444761132330100158918130636851231629068 : Rat) / 319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865)
def q11EdgeS003G012082P03LogH1 : Rat := ((84133768159166685575167333794524491697767516259233573811561795029462707585836270057033609294064386209 : Rat) / 250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955)
def q11EdgeS003G012082P03LogH2 : Rat := ((4394038291709736509872734898183260882524617404621255109651595929501731648608 : Rat) / 21733488915028487365430545957991921161762334790114510945283368169617055313665)
def q11EdgeS003G012082P03LogH3 : Rat := ((163792598161976742869362134781942031873481869637175 : Rat) / 1133104259558226281894681094061204766362849381397837)
def q11EdgeS003G012082P03LogH4 : Rat := ((42717315221590822894361108 : Rat) / 379773597078646623264120291)
def q11EdgeS003G012082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P03LogP1 : Rat := ((57805431057663985001601 : Rat) / 3836096940188349729940609)
def q11EdgeS003G012082P03LogP2 : Rat := ((3341467859762344015715298156326865079972563201 : Rat) / 14715639734522419245385468754041620342374667290881)
def q11EdgeS003G012082P03LogP3 : Rat := ((193154989998892205947361182150506042752783679425385626827052058684801 : Rat) / 56450620558515551598520898592186808212369700753544184273463293947057286529)
def q11EdgeS003G012082P03LogP4 : Rat := ((11165407457824739933608487766233281088259860483279085473020358787042984849000594937939366401 : Rat) / 216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161)
def q11EdgeS003G012082P03LogP5 : Rat := ((645421191034015302509919774085820302909476891323755583085982683623350644355919776750056716912385338552408910608001 : Rat) / 830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049)
def q11EdgeS003G012082P03LogP6 : Rat := ((37308850161472148101682206537001408301639377905488782143039283675130117528358955578821884844897870568864788446218727915619517209868409601 : Rat) / 3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841)
theorem q11EdgeS003G012082P03LogH6_exact : hsum (q11EdgeS003G012082P03LogY ^ 2) 6 0 = q11EdgeS003G012082P03LogH6 := by
  have hBridge1 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt2 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge6 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge8 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P03LogH5_exact : hsum (q11EdgeS003G012082P03LogY ^ 2) 5 1 = q11EdgeS003G012082P03LogH5 := by
  have hBridge1 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt2 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge6 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge8 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57805431057663985001601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3836096940188349729940609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH6)) = q11EdgeS003G012082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 5 0 q11EdgeS003G012082P03LogH6 q11EdgeS003G012082P03LogH5 q11EdgeS003G012082P03LogH6_exact hBridge32
theorem q11EdgeS003G012082P03LogH4_exact : hsum (q11EdgeS003G012082P03LogY ^ 2) 4 2 = q11EdgeS003G012082P03LogH4 := by
  have hBridge1 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt2 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge6 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge8 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogH4 = N3.frac (42717315221590822894361108) (379773597078646623264120291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42197066342071847029346699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57805431057663985001601 : Int) * (1 : Int) * (42197066342071847029346699 : Int) = (57805431057663985001601 : Int) * 3836096940188349729940609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH5) = N3.frac (57805431057663985001601) (42197066342071847029346699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42197066342071847029346699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (379773597078646623264120291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42197066342071847029346699 + (57805431057663985001601 : Int) * 9) * (379773597078646623264120291 : Int) = (42717315221590822894361108 : Int) * 9 * 42197066342071847029346699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH5)) = N3.frac (42717315221590822894361108) (379773597078646623264120291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (379773597078646623264120291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379773597078646623264120291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42717315221590822894361108 : Int) * 379773597078646623264120291 = (42717315221590822894361108 : Int) * 379773597078646623264120291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH5)) = q11EdgeS003G012082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 4 1 q11EdgeS003G012082P03LogH5 q11EdgeS003G012082P03LogH4 q11EdgeS003G012082P03LogH5_exact hBridge32
theorem q11EdgeS003G012082P03LogH3_exact : hsum (q11EdgeS003G012082P03LogY ^ 2) 3 3 = q11EdgeS003G012082P03LogH3 := by
  have hBridge1 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt2 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge6 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge8 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogH3 = N3.frac (163792598161976742869362134781942031873481869637175) (1133104259558226281894681094061204766362849381397837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P03LogH4 = N3.frac (42717315221590822894361108) (379773597078646623264120291) := rfl
  have hInt19 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379773597078646623264120291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161872037079746611699240156294457823766121340199691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57805431057663985001601 : Int) * (42717315221590822894361108 : Int) * (161872037079746611699240156294457823766121340199691 : Int) = (274365868890018738588854069640601158194361348212 : Int) * 3836096940188349729940609 * 379773597078646623264120291 := rfl
  have hBridge23 : ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH4) = N3.frac (274365868890018738588854069640601158194361348212) (161872037079746611699240156294457823766121340199691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161872037079746611699240156294457823766121340199691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1133104259558226281894681094061204766362849381397837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161872037079746611699240156294457823766121340199691 + (274365868890018738588854069640601158194361348212 : Int) * 7) * (1133104259558226281894681094061204766362849381397837 : Int) = (163792598161976742869362134781942031873481869637175 : Int) * 7 * 161872037079746611699240156294457823766121340199691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH4)) = N3.frac (163792598161976742869362134781942031873481869637175) (1133104259558226281894681094061204766362849381397837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1133104259558226281894681094061204766362849381397837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1133104259558226281894681094061204766362849381397837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163792598161976742869362134781942031873481869637175 : Int) * 1133104259558226281894681094061204766362849381397837 = (163792598161976742869362134781942031873481869637175 : Int) * 1133104259558226281894681094061204766362849381397837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH4)) = q11EdgeS003G012082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 3 2 q11EdgeS003G012082P03LogH4 q11EdgeS003G012082P03LogH3 q11EdgeS003G012082P03LogH4_exact hBridge32
theorem q11EdgeS003G012082P03LogH2_exact : hsum (q11EdgeS003G012082P03LogY ^ 2) 2 4 = q11EdgeS003G012082P03LogH2 := by
  have hBridge1 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt2 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge6 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge8 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogH2 = N3.frac (4394038291709736509872734898183260882524617404621255109651595929501731648608) (21733488915028487365430545957991921161762334790114510945283368169617055313665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P03LogH3 = N3.frac (163792598161976742869362134781942031873481869637175) (1133104259558226281894681094061204766362849381397837) := rfl
  have hInt19 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1133104259558226281894681094061204766362849381397837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4346697783005697473086109191598384232352466958022902189056673633923411062733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57805431057663985001601 : Int) * (163792598161976742869362134781942031873481869637175 : Int) * (4346697783005697473086109191598384232352466958022902189056673633923411062733 : Int) = (9468101740807807357325141316975330034430089319670584118984459115664117175 : Int) * 3836096940188349729940609 * 1133104259558226281894681094061204766362849381397837 := rfl
  have hBridge23 : ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH3) = N3.frac (9468101740807807357325141316975330034430089319670584118984459115664117175) (4346697783005697473086109191598384232352466958022902189056673633923411062733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4346697783005697473086109191598384232352466958022902189056673633923411062733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21733488915028487365430545957991921161762334790114510945283368169617055313665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4346697783005697473086109191598384232352466958022902189056673633923411062733 + (9468101740807807357325141316975330034430089319670584118984459115664117175 : Int) * 5) * (21733488915028487365430545957991921161762334790114510945283368169617055313665 : Int) = (4394038291709736509872734898183260882524617404621255109651595929501731648608 : Int) * 5 * 4346697783005697473086109191598384232352466958022902189056673633923411062733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH3)) = N3.frac (4394038291709736509872734898183260882524617404621255109651595929501731648608) (21733488915028487365430545957991921161762334790114510945283368169617055313665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21733488915028487365430545957991921161762334790114510945283368169617055313665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21733488915028487365430545957991921161762334790114510945283368169617055313665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4394038291709736509872734898183260882524617404621255109651595929501731648608 : Int) * 21733488915028487365430545957991921161762334790114510945283368169617055313665 = (4394038291709736509872734898183260882524617404621255109651595929501731648608 : Int) * 21733488915028487365430545957991921161762334790114510945283368169617055313665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH3)) = q11EdgeS003G012082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 2 3 q11EdgeS003G012082P03LogH3 q11EdgeS003G012082P03LogH2 q11EdgeS003G012082P03LogH3_exact hBridge32
theorem q11EdgeS003G012082P03LogH1_exact : hsum (q11EdgeS003G012082P03LogY ^ 2) 1 5 = q11EdgeS003G012082P03LogH1 := by
  have hBridge1 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt2 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge6 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge8 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogH1 = N3.frac (84133768159166685575167333794524491697767516259233573811561795029462707585836270057033609294064386209) (250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P03LogH2 = N3.frac (4394038291709736509872734898183260882524617404621255109651595929501731648608) (21733488915028487365430545957991921161762334790114510945283368169617055313665) := rfl
  have hInt19 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21733488915028487365430545957991921161762334790114510945283368169617055313665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83371770326558197163169614029416975085177821633621941578967484048467863109247688737862141528316121985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57805431057663985001601 : Int) * (4394038291709736509872734898183260882524617404621255109651595929501731648608 : Int) * (83371770326558197163169614029416975085177821633621941578967484048467863109247688737862141528316121985 : Int) = (253999277536162803999239921702505537529898208537210744198103660331614825529527106390489255249421408 : Int) * 3836096940188349729940609 * 21733488915028487365430545957991921161762334790114510945283368169617055313665 := rfl
  have hBridge23 : ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH2) = N3.frac (253999277536162803999239921702505537529898208537210744198103660331614825529527106390489255249421408) (83371770326558197163169614029416975085177821633621941578967484048467863109247688737862141528316121985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83371770326558197163169614029416975085177821633621941578967484048467863109247688737862141528316121985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83371770326558197163169614029416975085177821633621941578967484048467863109247688737862141528316121985 + (253999277536162803999239921702505537529898208537210744198103660331614825529527106390489255249421408 : Int) * 3) * (250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955 : Int) = (84133768159166685575167333794524491697767516259233573811561795029462707585836270057033609294064386209 : Int) * 3 * 83371770326558197163169614029416975085177821633621941578967484048467863109247688737862141528316121985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH2)) = N3.frac (84133768159166685575167333794524491697767516259233573811561795029462707585836270057033609294064386209) (250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84133768159166685575167333794524491697767516259233573811561795029462707585836270057033609294064386209 : Int) * 250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955 = (84133768159166685575167333794524491697767516259233573811561795029462707585836270057033609294064386209 : Int) * 250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH2)) = q11EdgeS003G012082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 1 4 q11EdgeS003G012082P03LogH2 q11EdgeS003G012082P03LogH1 q11EdgeS003G012082P03LogH2_exact hBridge32
theorem q11EdgeS003G012082P03LogH0_exact : hsum (q11EdgeS003G012082P03LogY ^ 2) 0 6 = q11EdgeS003G012082P03LogH0 := by
  have hBridge1 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt2 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge6 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge8 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P03LogH0 = N3.frac (321443322626111149697153483919213454652123530121812540269371479215027931474465901437303444761132330100158918130636851231629068) (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P03LogH1 = N3.frac (84133768159166685575167333794524491697767516259233573811561795029462707585836270057033609294064386209) (250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955) := rfl
  have hInt19 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57805431057663985001601 : Int) * (84133768159166685575167333794524491697767516259233573811561795029462707585836270057033609294064386209 : Int) * (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 : Int) = (1621129578315398401924131386480781684889556429320742922038489683369691545750185882736813683532885548583933747623259982440203 : Int) * 3836096940188349729940609 * 250115310979674591489508842088250925255533464900865824736902452145403589327743066213586424584948365955 := rfl
  have hBridge23 : ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH1) = N3.frac (1621129578315398401924131386480781684889556429320742922038489683369691545750185882736813683532885548583933747623259982440203) (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 + (1621129578315398401924131386480781684889556429320742922038489683369691545750185882736813683532885548583933747623259982440203 : Int) * 1) * (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 : Int) = (321443322626111149697153483919213454652123530121812540269371479215027931474465901437303444761132330100158918130636851231629068 : Int) * 1 * 319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH1)) = N3.frac (321443322626111149697153483919213454652123530121812540269371479215027931474465901437303444761132330100158918130636851231629068) (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (321443322626111149697153483919213454652123530121812540269371479215027931474465901437303444761132330100158918130636851231629068 : Int) * 319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 = (321443322626111149697153483919213454652123530121812540269371479215027931474465901437303444761132330100158918130636851231629068 : Int) * 319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P03LogY ^ 2) * q11EdgeS003G012082P03LogH1)) = q11EdgeS003G012082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 0 5 q11EdgeS003G012082P03LogH1 q11EdgeS003G012082P03LogH0 q11EdgeS003G012082P03LogH1_exact hBridge32
theorem q11EdgeS003G012082P03LogP0_exact : (q11EdgeS003G012082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P03LogP0 := by
  have hBridge1 : q11EdgeS003G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P03LogP1_exact : (q11EdgeS003G012082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P03LogP1 := by
  have hBridge1 : q11EdgeS003G012082P03LogP1 = N3.frac (57805431057663985001601) (3836096940188349729940609) := rfl
  have hBridge2 : q11EdgeS003G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt4 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge8 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge10 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (57805431057663985001601 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1 * 3836096940188349729940609 := rfl
  have hBridge15 : (q11EdgeS003G012082P03LogP0 * (q11EdgeS003G012082P03LogY ^ 2)) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57805431057663985001601 : Int) * 3836096940188349729940609 = (57805431057663985001601 : Int) * 3836096940188349729940609 := rfl
  have hBridge19 : (q11EdgeS003G012082P03LogP0 * (q11EdgeS003G012082P03LogY ^ 2)) = q11EdgeS003G012082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 0 q11EdgeS003G012082P03LogP0 q11EdgeS003G012082P03LogP1 q11EdgeS003G012082P03LogP0_exact hBridge19
theorem q11EdgeS003G012082P03LogP2_exact : (q11EdgeS003G012082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P03LogP2 := by
  have hBridge1 : q11EdgeS003G012082P03LogP2 = N3.frac (3341467859762344015715298156326865079972563201) (14715639734522419245385468754041620342374667290881) := rfl
  have hBridge2 : q11EdgeS003G012082P03LogP1 = N3.frac (57805431057663985001601) (3836096940188349729940609) := rfl
  have hBridge3 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt4 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge8 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge10 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge9.trans hBridge8
  have hInt11 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14715639734522419245385468754041620342374667290881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57805431057663985001601 : Int) * (57805431057663985001601 : Int) * (14715639734522419245385468754041620342374667290881 : Int) = (3341467859762344015715298156326865079972563201 : Int) * 3836096940188349729940609 * 3836096940188349729940609 := rfl
  have hBridge15 : (q11EdgeS003G012082P03LogP1 * (q11EdgeS003G012082P03LogY ^ 2)) = N3.frac (3341467859762344015715298156326865079972563201) (14715639734522419245385468754041620342374667290881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14715639734522419245385468754041620342374667290881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14715639734522419245385468754041620342374667290881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3341467859762344015715298156326865079972563201 : Int) * 14715639734522419245385468754041620342374667290881 = (3341467859762344015715298156326865079972563201 : Int) * 14715639734522419245385468754041620342374667290881 := rfl
  have hBridge19 : (q11EdgeS003G012082P03LogP1 * (q11EdgeS003G012082P03LogY ^ 2)) = q11EdgeS003G012082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 1 q11EdgeS003G012082P03LogP1 q11EdgeS003G012082P03LogP2 q11EdgeS003G012082P03LogP1_exact hBridge19
theorem q11EdgeS003G012082P03LogP3_exact : (q11EdgeS003G012082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P03LogP3 := by
  have hBridge1 : q11EdgeS003G012082P03LogP3 = N3.frac (193154989998892205947361182150506042752783679425385626827052058684801) (56450620558515551598520898592186808212369700753544184273463293947057286529) := rfl
  have hBridge2 : q11EdgeS003G012082P03LogP2 = N3.frac (3341467859762344015715298156326865079972563201) (14715639734522419245385468754041620342374667290881) := rfl
  have hBridge3 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt4 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge8 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge10 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge9.trans hBridge8
  have hInt11 : (14715639734522419245385468754041620342374667290881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56450620558515551598520898592186808212369700753544184273463293947057286529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3341467859762344015715298156326865079972563201 : Int) * (57805431057663985001601 : Int) * (56450620558515551598520898592186808212369700753544184273463293947057286529 : Int) = (193154989998892205947361182150506042752783679425385626827052058684801 : Int) * 14715639734522419245385468754041620342374667290881 * 3836096940188349729940609 := rfl
  have hBridge15 : (q11EdgeS003G012082P03LogP2 * (q11EdgeS003G012082P03LogY ^ 2)) = N3.frac (193154989998892205947361182150506042752783679425385626827052058684801) (56450620558515551598520898592186808212369700753544184273463293947057286529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56450620558515551598520898592186808212369700753544184273463293947057286529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56450620558515551598520898592186808212369700753544184273463293947057286529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193154989998892205947361182150506042752783679425385626827052058684801 : Int) * 56450620558515551598520898592186808212369700753544184273463293947057286529 = (193154989998892205947361182150506042752783679425385626827052058684801 : Int) * 56450620558515551598520898592186808212369700753544184273463293947057286529 := rfl
  have hBridge19 : (q11EdgeS003G012082P03LogP2 * (q11EdgeS003G012082P03LogY ^ 2)) = q11EdgeS003G012082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 2 q11EdgeS003G012082P03LogP2 q11EdgeS003G012082P03LogP3 q11EdgeS003G012082P03LogP2_exact hBridge19
theorem q11EdgeS003G012082P03LogP4_exact : (q11EdgeS003G012082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P03LogP4 := by
  have hBridge1 : q11EdgeS003G012082P03LogP4 = N3.frac (11165407457824739933608487766233281088259860483279085473020358787042984849000594937939366401) (216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161) := rfl
  have hBridge2 : q11EdgeS003G012082P03LogP3 = N3.frac (193154989998892205947361182150506042752783679425385626827052058684801) (56450620558515551598520898592186808212369700753544184273463293947057286529) := rfl
  have hBridge3 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt4 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge8 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge10 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge9.trans hBridge8
  have hInt11 : (56450620558515551598520898592186808212369700753544184273463293947057286529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193154989998892205947361182150506042752783679425385626827052058684801 : Int) * (57805431057663985001601 : Int) * (216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161 : Int) = (11165407457824739933608487766233281088259860483279085473020358787042984849000594937939366401 : Int) * 56450620558515551598520898592186808212369700753544184273463293947057286529 * 3836096940188349729940609 := rfl
  have hBridge15 : (q11EdgeS003G012082P03LogP3 * (q11EdgeS003G012082P03LogY ^ 2)) = N3.frac (11165407457824739933608487766233281088259860483279085473020358787042984849000594937939366401) (216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11165407457824739933608487766233281088259860483279085473020358787042984849000594937939366401 : Int) * 216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161 = (11165407457824739933608487766233281088259860483279085473020358787042984849000594937939366401 : Int) * 216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161 := rfl
  have hBridge19 : (q11EdgeS003G012082P03LogP3 * (q11EdgeS003G012082P03LogY ^ 2)) = q11EdgeS003G012082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 3 q11EdgeS003G012082P03LogP3 q11EdgeS003G012082P03LogP4 q11EdgeS003G012082P03LogP3_exact hBridge19
theorem q11EdgeS003G012082P03LogP5_exact : (q11EdgeS003G012082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P03LogP5 := by
  have hBridge1 : q11EdgeS003G012082P03LogP5 = N3.frac (645421191034015302509919774085820302909476891323755583085982683623350644355919776750056716912385338552408910608001) (830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049) := rfl
  have hBridge2 : q11EdgeS003G012082P03LogP4 = N3.frac (11165407457824739933608487766233281088259860483279085473020358787042984849000594937939366401) (216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161) := rfl
  have hBridge3 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt4 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge8 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge10 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge9.trans hBridge8
  have hInt11 : (216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11165407457824739933608487766233281088259860483279085473020358787042984849000594937939366401 : Int) * (57805431057663985001601 : Int) * (830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049 : Int) = (645421191034015302509919774085820302909476891323755583085982683623350644355919776750056716912385338552408910608001 : Int) * 216550052796255057566674322154329805416046289957459588516798659866150293790253736981460107865756161 * 3836096940188349729940609 := rfl
  have hBridge15 : (q11EdgeS003G012082P03LogP4 * (q11EdgeS003G012082P03LogY ^ 2)) = N3.frac (645421191034015302509919774085820302909476891323755583085982683623350644355919776750056716912385338552408910608001) (830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (645421191034015302509919774085820302909476891323755583085982683623350644355919776750056716912385338552408910608001 : Int) * 830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049 = (645421191034015302509919774085820302909476891323755583085982683623350644355919776750056716912385338552408910608001 : Int) * 830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049 := rfl
  have hBridge19 : (q11EdgeS003G012082P03LogP4 * (q11EdgeS003G012082P03LogY ^ 2)) = q11EdgeS003G012082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 4 q11EdgeS003G012082P03LogP4 q11EdgeS003G012082P03LogP5 q11EdgeS003G012082P03LogP4_exact hBridge19
theorem q11EdgeS003G012082P03LogP6_exact : (q11EdgeS003G012082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P03LogP6 := by
  have hBridge1 : q11EdgeS003G012082P03LogP6 = N3.frac (37308850161472148101682206537001408301639377905488782143039283675130117528358955578821884844897870568864788446218727915619517209868409601) (3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841) := rfl
  have hBridge2 : q11EdgeS003G012082P03LogP5 = N3.frac (645421191034015302509919774085820302909476891323755583085982683623350644355919776750056716912385338552408910608001) (830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049) := rfl
  have hBridge3 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hInt4 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge8 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge10 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge9.trans hBridge8
  have hInt11 : (830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (645421191034015302509919774085820302909476891323755583085982683623350644355919776750056716912385338552408910608001 : Int) * (57805431057663985001601 : Int) * (3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841 : Int) = (37308850161472148101682206537001408301639377905488782143039283675130117528358955578821884844897870568864788446218727915619517209868409601 : Int) * 830706994929339613753842474110993955759049282318160512590475297484826597217443417024848392409349206627467491903931405842049 * 3836096940188349729940609 := rfl
  have hBridge15 : (q11EdgeS003G012082P03LogP5 * (q11EdgeS003G012082P03LogY ^ 2)) = N3.frac (37308850161472148101682206537001408301639377905488782143039283675130117528358955578821884844897870568864788446218727915619517209868409601) (3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37308850161472148101682206537001408301639377905488782143039283675130117528358955578821884844897870568864788446218727915619517209868409601 : Int) * 3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841 = (37308850161472148101682206537001408301639377905488782143039283675130117528358955578821884844897870568864788446218727915619517209868409601 : Int) * 3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841 := rfl
  have hBridge19 : (q11EdgeS003G012082P03LogP5 * (q11EdgeS003G012082P03LogY ^ 2)) = q11EdgeS003G012082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03LogY ^ 2) 5 q11EdgeS003G012082P03LogP5 q11EdgeS003G012082P03LogP6 q11EdgeS003G012082P03LogP5_exact hBridge19
def q11EdgeS003G012082P03LogPositive : QI := ⟨((313234291135 : Rat) / 274877906944), ((1252937164549 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P03LogPositive_exact : logPos q11EdgeS003G012082P03LogArgument q11EdgeS003G012082P03LogK = q11EdgeS003G012082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P03LogArgument q11EdgeS003G012082P03LogK q11EdgeS003G012082P03LogDown q11EdgeS003G012082P03LogUp q11EdgeS003G012082P03LogY q11EdgeS003G012082P03LogH0 q11EdgeS003G012082P03LogP6 q11EdgeS003G012082P03LogPositive
    q11EdgeS003G012082P03LogDown_exact q11EdgeS003G012082P03LogUp_exact q11EdgeS003G012082P03LogY_exact q11EdgeS003G012082P03LogH0_exact q11EdgeS003G012082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P03LogDown = N3.frac (859084027327) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P03LogUp = N3.frac (13423187927) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G012082P03LogY = N3.frac (-240427600449) (1958595655103) := rfl
  have hBridge7 : q11EdgeS003G012082P03LogH0 = N3.frac (321443322626111149697153483919213454652123530121812540269371479215027931474465901437303444761132330100158918130636851231629068) (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865) := rfl
  have hBridge8 : q11EdgeS003G012082P03LogP6 = N3.frac (37308850161472148101682206537001408301639377905488782143039283675130117528358955578821884844897870568864788446218727915619517209868409601) (3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (859084027327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859084027326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1958595655103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1958595655102 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-240427600449 : Int) * 1 < (0 : Int) * 1958595655103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240427600448 rfl
  have hBridge16 : q11EdgeS003G012082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082P03LogY) = N3.frac (240427600449) (1958595655103) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-240427600449) (1958595655103))
  have hInt18 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-240427600449 : Int) * (321443322626111149697153483919213454652123530121812540269371479215027931474465901437303444761132330100158918130636851231629068 : Int) * (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 : Int) = (-77283846739349652914051245184356999069445736389518561731562168837066843664917839196442607441000866106137384519716858853833567112478251532 : Int) * 1958595655103 * 319822193047795751295229352532732672967233973692491797347332989531658239928715715554566631077599444551574984383013591249188865 := rfl
  have hBridge22 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0) = N3.frac (-77283846739349652914051245184356999069445736389518561731562168837066843664917839196442607441000866106137384519716858853833567112478251532) (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77283846739349652914051245184356999069445736389518561731562168837066843664917839196442607441000866106137384519716858853833567112478251532 : Int) * (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 : Int) = (-154567693478699305828102490368713998138891472779037123463124337674133687329835678392885214882001732212274769039433717707667134224956503064 : Int) * 1 * 626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) = N3.frac (-154567693478699305828102490368713998138891472779037123463124337674133687329835678392885214882001732212274769039433717707667134224956503064) (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6241403033075267059936840674603691777203521900763660605382144806245242727019393125121238121223555338669540741867006327420522646223873225744326895606489532242623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240427600449 : Int) * (37308850161472148101682206537001408301639377905488782143039283675130117528358955578821884844897870568864788446218727915619517209868409601 : Int) * (6241403033075267059936840674603691777203521900763660605382144806245242727019393125121238121223555338669540741867006327420522646223873225744326895606489532242623 : Int) = (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849 : Int) * 1958595655103 * 3186672561441498646696612994372205241506667572428814484131987372544052757866123056961967704536990134955767967312560093873653036647263961672404867841 := rfl
  have hBridge32 : ((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) = N3.frac (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849) (6241403033075267059936840674603691777203521900763660605382144806245242727019393125121238121223555338669540741867006327420522646223873225744326895606489532242623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1958595655103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-240427600449 : Int) * (-240427600449 : Int) * (3836096940188349729940609 : Int) = (57805431057663985001601 : Int) * 1958595655103 * 1958595655103 := rfl
  have hBridge37 : (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) = N3.frac (57805431057663985001601) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082P03LogY ^ 2) = (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogY) := pow_two q11EdgeS003G012082P03LogY
  have hBridge39 : (q11EdgeS003G012082P03LogY ^ 2) = N3.frac (57805431057663985001601) (3836096940188349729940609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3836096940188349729940609 - (57805431057663985001601 : Int) * 1) * (3836096940188349729940609 : Int) = (3778291509130685744939008 : Int) * 1 * 3836096940188349729940609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2)) = N3.frac (3778291509130685744939008) (3836096940188349729940609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6241403033075267059936840674603691777203521900763660605382144806245242727019393125121238121223555338669540741867006327420522646223873225744326895606489532242623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3836096940188349729940609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6147352492028769719668616075972199155344134862955897149443983694701745439149695157876238293235700897008268462991463481313145674503188800199262390574951616741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3778291509130685744939008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849 : Int) * 3836096940188349729940609 * (6147352492028769719668616075972199155344134862955897149443983694701745439149695157876238293235700897008268462991463481313145674503188800199262390574951616741376 : Int) = (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849 : Int) * 6241403033075267059936840674603691777203521900763660605382144806245242727019393125121238121223555338669540741867006327420522646223873225744326895606489532242623 * (3778291509130685744939008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))) = N3.frac (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849) (6147352492028769719668616075972199155344134862955897149443983694701745439149695157876238293235700897008268462991463481313145674503188800199262390574951616741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6147352492028769719668616075972199155344134862955897149443983694701745439149695157876238293235700897008268462991463481313145674503188800199262390574951616741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849 : Int) * (3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688 : Int) = (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849 : Int) * 1 * 6147352492028769719668616075972199155344134862955897149443983694701745439149695157876238293235700897008268462991463481313145674503188800199262390574951616741376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2)))) = N3.frac (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849) (3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G012082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G012082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G012082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((13423187927 : Int) * 1099511627776 - (859084027327 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G012082P03LogUp - q11EdgeS003G012082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (859084027327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (859084027327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (859084027327 : Int) = (1 : Int) * 1099511627776 * (859084027327 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082P03LogUp - q11EdgeS003G012082P03LogDown) / q11EdgeS003G012082P03LogDown) = N3.frac (1) (859084027327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-154567693478699305828102490368713998138891472779037123463124337674133687329835678392885214882001732212274769039433717707667134224956503064 : Int) * 3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688 - (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849 : Int) * 626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095) * (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) = (-292000901931695506638277063678782689423918855513774111746905012427960463937598747898834382833964457672781171459115186017336141570465421449376144646847814674237121 : Int) * 626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 * 3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) = N3.frac (-292000901931695506638277063678782689423918855513774111746905012427960463937598747898834382833964457672781171459115186017336141570465421449376144646847814674237121) (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-292000901931695506638277063678782689423918855513774111746905012427960463937598747898834382833964457672781171459115186017336141570465421449376144646847814674237121 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880) * (112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 : Int) = (128602201123723432887366698191641025138624008730220729099334596002745887351302040905924605630610211222032100719181161778799791822253854562563250390955659992353652977467313757967 : Int) * 1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) + ((q11EdgeS003G012082P03LogK : Rat) * L2.lo)) = N3.frac (128602201123723432887366698191641025138624008730220729099334596002745887351302040905924605630610211222032100719181161778799791822253854562563250390955659992353652977467313757967) (112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-154567693478699305828102490368713998138891472779037123463124337674133687329835678392885214882001732212274769039433717707667134224956503064 : Int) * 3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688 + (8970077319834034757433003378050870529696864022745775397138254861955352215194698398555927655626193561341939696052387840157611870040521263416303510849 : Int) * 626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095) * (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) = (-292000901924788547102004856915559276822819685205907526449390765372164007693893126693134465067076393377949002416881892451375802933544060309444943274017260970883391 : Int) * 626402357708925651698219794482482081861031883558123839697953574261641611591090908928047837738694602930120930608075499018057733162048028095 * 3073676246014384859834308037986099577672067431477948574721991847350872719574847578938119146617850448504134231495731740656572837251594400099631195287475808370688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) = N3.frac (-292000901924788547102004856915559276822819685205907526449390765372164007693893126693134465067076393377949002416881892451375802933544060309444943274017260970883391) (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (859084027327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-292000901924788547102004856915559276822819685205907526449390765372164007693893126693134465067076393377949002416881892451375802933544060309444943274017260970883391 : Int) * 859084027327 + (1 : Int) * 1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880) * (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) = (-292000901923411073750070326784953534292913969091219973549962709304774231248668136961777552437926246879280863965263805964188976866711964013831047108104012110149951 : Int) * 1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 * 859084027327 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) + ((q11EdgeS003G012082P03LogUp - q11EdgeS003G012082P03LogDown) / q11EdgeS003G012082P03LogDown)) = N3.frac (-292000901923411073750070326784953534292913969091219973549962709304774231248668136961777552437926246879280863965263805964188976866711964013831047108104012110149951) (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-292000901923411073750070326784953534292913969091219973549962709304774231248668136961777552437926246879280863965263805964188976866711964013831047108104012110149951 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880) * (112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 : Int) = (128602201124513497974739808734249308322015322627525591586340763895719239124703925429270267021879021821290777175322359450546555820476698769931210235871768147810566545999433162993 : Int) * 1183365354715538171036208594624648337403745961119010201267966861230085997036316317891175871447872422674091679125856720152780542341863844038358010185678186222714880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) + ((q11EdgeS003G012082P03LogUp - q11EdgeS003G012082P03LogDown) / q11EdgeS003G012082P03LogDown)) + ((q11EdgeS003G012082P03LogK : Rat) * L2.hi)) = N3.frac (128602201124513497974739808734249308322015322627525591586340763895719239124703925429270267021879021821290777175322359450546555820476698769931210235871768147810566545999433162993) (112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1252937164540 : Int) * 112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 ≤ (128602201123723432887366698191641025138624008730220729099334596002745887351302040905924605630610211222032100719181161778799791822253854562563250390955659992353652977467313757967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95172647091644634780657754420047997261239087401719956525630192395833702652068285753783037850974956372670276823779766427440300002535871086590068719305647194915199856415858491392 rfl
  have hInt115 : (128602201123723432887366698191641025138624008730220729099334596002745887351302040905924605630610211222032100719181161778799791822253854562563250390955659992353652977467313757967 : Int) * 1099511627776 < ((1252937164540 : Int)+1) * 112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17681867480073406738145708049496254886792715836100687973954659940104369269882657038267883727229429639797267648519496587618269175269442408889325257447414693084800143584141508607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) + ((q11EdgeS003G012082P03LogK : Rat) * L2.lo))) = N3.frac (1252937164540) 1099511627776 := root129_rdn_cert (1252937164540 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1252937164549 : Int)-1) * 112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 < (128602201124513497974739808734249308322015322627525591586340763895719239124703925429270267021879021821290777175322359450546555820476698769931210235871768147810566545999433162993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61022280784496739185850102375044651282024513907146109484029534672091480566230773238662441195689237456065244801851471253485152211691384794669513074581046860606737815749754093567 rfl
  have hInt119 : (128602201124513497974739808734249308322015322627525591586340763895719239124703925429270267021879021821290777175322359450546555820476698769931210235871768147810566545999433162993 : Int) * 1099511627776 ≤ (1252937164549 : Int) * 112854514571718041518803462469544252148031803237820644499584852335938071921950942792050921578204386012467544472299263015058569177805313495479393976753061888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51832233787221302332953360094499600866007289330674535015555317663846591355720169553388480382515148556402299670447791761573416966113928700809880902172015027393262184250245906432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) + ((q11EdgeS003G012082P03LogUp - q11EdgeS003G012082P03LogDown) / q11EdgeS003G012082P03LogDown)) + ((q11EdgeS003G012082P03LogK : Rat) * L2.hi))) = N3.frac (1252937164549) 1099511627776 := root129_rup_cert (1252937164549 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082P03LogPositive.lo = N3.frac (313234291135) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G012082P03LogPositive.hi = N3.frac (1252937164549) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1252937164540 : Int) * 274877906944 = (313234291135 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) + ((q11EdgeS003G012082P03LogK : Rat) * L2.lo))) = q11EdgeS003G012082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1252937164549 : Int) * 1099511627776 = (1252937164549 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082P03LogY * q11EdgeS003G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P03LogY) * q11EdgeS003G012082P03LogP6) / ((1 : Rat) - (q11EdgeS003G012082P03LogY ^ 2))))) + ((q11EdgeS003G012082P03LogUp - q11EdgeS003G012082P03LogDown) / q11EdgeS003G012082P03LogDown)) + ((q11EdgeS003G012082P03LogK : Rat) * L2.hi))) = q11EdgeS003G012082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082P03LogValue : QI := ⟨((313234291135 : Rat) / 274877906944), ((1252937164549 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P03LogValue_exact : logI q11EdgeS003G012082P03LogArgument = q11EdgeS003G012082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P03LogArgument q11EdgeS003G012082P03LogK q11EdgeS003G012082P03LogPositive q11EdgeS003G012082P03LogValue q11EdgeS003G012082P03LogK_exact q11EdgeS003G012082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P03LogArgument = N3.frac (5007609792947179968949641855474749380333201) (1602266198522401872290600836780543501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1602266198522401872290600836780543501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1602266198522401872290600836780543501562499 rfl
  have hInt7 : (0 : Int) * 1602266198522401872290600836780543501562500 < (5007609792947179968949641855474749380333201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007609792947179968949641855474749380333200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P03LogPositive.lo = N3.frac (313234291135) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G012082P03LogPositive.hi = N3.frac (1252937164549) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G012082P03LogValue.lo = N3.frac (313234291135) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G012082P03LogValue.hi = N3.frac (1252937164549) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (313234291135 : Int) * 274877906944 = (313234291135 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G012082P03LogPositive.lo = q11EdgeS003G012082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1252937164549 : Int) * 1099511627776 = (1252937164549 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G012082P03LogPositive.hi = q11EdgeS003G012082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P03AtanMagnitude : Rat := ((2214496769636039613399 : Rat) / 321891053337500000000)
def q11EdgeS003G012082P03AtanReduced : Rat := ((321891053337500000000 : Rat) / 2214496769636039613399)
def q11EdgeS003G012082P03AtanRatio : Rat := ((-926932556286039613399 : Rat) / 9179878131881658453596)
def q11EdgeS003G012082P03AtanDown : Rat := ((-111022511319 : Rat) / 1099511627776)
def q11EdgeS003G012082P03AtanUp : Rat := ((-55511255659 : Rat) / 549755813888)
def q11EdgeS003G012082P03AtanIndex : Nat := 1
theorem q11EdgeS003G012082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P03AtanArgument = q11EdgeS003G012082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P03AtanArgument = N3.frac (2214496769636039613399) (321891053337500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (321891053337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321891053337499999999 rfl
  have hInt5 : (0 : Int) * 321891053337500000000 ≤ (2214496769636039613399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2214496769636039613399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P03AtanMagnitude = N3.frac (2214496769636039613399) (321891053337500000000) := rfl
  have hInt8 : (321891053337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (321891053337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2214496769636039613399 : Int) * 321891053337500000000 = (2214496769636039613399 : Int) * 321891053337500000000 := rfl
  have hBridge11 : q11EdgeS003G012082P03AtanArgument = q11EdgeS003G012082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P03AtanMagnitude = q11EdgeS003G012082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P03AtanMagnitude = N3.frac (2214496769636039613399) (321891053337500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (321891053337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321891053337499999999 rfl
  have hInt5 : (1 : Int) * 321891053337500000000 < (2214496769636039613399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892605716298539613398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (321891053337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 321891053337500000000 * (2214496769636039613399 : Int) = (321891053337500000000 : Int) * 1 * (2214496769636039613399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P03AtanMagnitude) = N3.frac (321891053337500000000) (2214496769636039613399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P03AtanReduced = N3.frac (321891053337500000000) (2214496769636039613399) := rfl
  have hInt14 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (321891053337500000000 : Int) * 2214496769636039613399 = (321891053337500000000 : Int) * 2214496769636039613399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P03AtanMagnitude) = q11EdgeS003G012082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P03AtanIndex_exact : atIdx q11EdgeS003G012082P03AtanReduced = q11EdgeS003G012082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P03AtanReduced = N3.frac (321891053337500000000) (2214496769636039613399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2214496769636039613399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214496769636039613398 rfl
  have hInt12 : (1 : Int) * 2214496769636039613399 ≤ (321891053337500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360631657063960386601 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2214496769636039613399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214496769636039613398 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (321891053337500000000 : Int) * 8 < (3 : Int) * 2214496769636039613399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4068361882208118840196 rfl
  have hBridge25 : q11EdgeS003G012082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G012082P03AtanIndex]
theorem q11EdgeS003G012082P03AtanRatio_exact : (q11EdgeS003G012082P03AtanReduced - (q11EdgeS003G012082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P03AtanReduced * ((q11EdgeS003G012082P03AtanIndex : Rat) / 4)) = q11EdgeS003G012082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P03AtanReduced = N3.frac (321891053337500000000) (2214496769636039613399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G012082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G012082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8857987078544158453596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((321891053337500000000 : Int) * 4 - (1 : Int) * 2214496769636039613399) * (8857987078544158453596 : Int) = (-926932556286039613399 : Int) * 2214496769636039613399 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082P03AtanReduced - ((q11EdgeS003G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-926932556286039613399) (8857987078544158453596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (321891053337500000000 : Int) * (1 : Int) * (2214496769636039613399 : Int) = (80472763334375000000 : Int) * 2214496769636039613399 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082P03AtanReduced * ((q11EdgeS003G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (80472763334375000000) (2214496769636039613399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2214496769636039613399 + (80472763334375000000 : Int) * 1) * (2214496769636039613399 : Int) = (2294969532970414613399 : Int) * 1 * 2214496769636039613399 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P03AtanReduced * ((q11EdgeS003G012082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2294969532970414613399) (2214496769636039613399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8857987078544158453596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2214496769636039613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9179878131881658453596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2294969532970414613399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-926932556286039613399 : Int) * 2214496769636039613399 * (9179878131881658453596 : Int) = (-926932556286039613399 : Int) * 8857987078544158453596 * (2294969532970414613399 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P03AtanReduced - ((q11EdgeS003G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P03AtanReduced * ((q11EdgeS003G012082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-926932556286039613399) (9179878131881658453596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P03AtanRatio = N3.frac (-926932556286039613399) (9179878131881658453596) := rfl
  have hInt35 : (9179878131881658453596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9179878131881658453596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-926932556286039613399 : Int) * 9179878131881658453596 = (-926932556286039613399 : Int) * 9179878131881658453596 := rfl
  have hBridge38 : ((q11EdgeS003G012082P03AtanReduced - ((q11EdgeS003G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P03AtanReduced * ((q11EdgeS003G012082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P03AtanDown_exact : rdn q11EdgeS003G012082P03AtanRatio = q11EdgeS003G012082P03AtanDown := by
  have hBridge1 : q11EdgeS003G012082P03AtanRatio = N3.frac (-926932556286039613399) (9179878131881658453596) := rfl
  have hInt2 : 0 < (9179878131881658453596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111022511319 : Int) * 9179878131881658453596 ≤ (-926932556286039613399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3239844040101716082500 rfl
  have hInt4 : (-926932556286039613399 : Int) * 1099511627776 < ((-111022511319 : Int)+1) * 9179878131881658453596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5940034091779942371095 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P03AtanRatio) = N3.frac (-111022511319) 1099511627776 := root129_rdn_cert (-111022511319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111022511319 : Int) * 1099511627776 = (-111022511319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P03AtanRatio) = q11EdgeS003G012082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P03AtanUp_exact : rup q11EdgeS003G012082P03AtanRatio = q11EdgeS003G012082P03AtanUp := by
  have hBridge1 : q11EdgeS003G012082P03AtanRatio = N3.frac (-926932556286039613399) (9179878131881658453596) := rfl
  have hInt2 : 0 < (9179878131881658453596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111022511318 : Int)-1) * 9179878131881658453596 < (-926932556286039613399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3239844040101716082499 rfl
  have hInt4 : (-926932556286039613399 : Int) * 1099511627776 ≤ (-111022511318 : Int) * 9179878131881658453596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5940034091779942371096 rfl
  have hBridge5 : (rup q11EdgeS003G012082P03AtanRatio) = N3.frac (-111022511318) 1099511627776 := root129_rup_cert (-111022511318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P03AtanUp = N3.frac (-55511255659) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111022511318 : Int) * 549755813888 = (-55511255659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P03AtanRatio) = q11EdgeS003G012082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P03AtanH0 : Rat := ((990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G012082P03AtanH1 : Rat := ((817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G012082P03AtanH2 : Rat := ((135064219893939260825055541796911391838406443901356035546323285708873084877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G012082P03AtanH3 : Rat := ((15950093330130657788718421349040993100888809465575 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G012082P03AtanH4 : Rat := ((13187250033584723573690087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P03AtanP1 : Rat := ((12325998019577483119761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082P03AtanP2 : Rat := ((151930227178628035941693538260526897468697121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082P03AtanP3 : Rat := ((1872691679317726271732286943323744466063840517906880686275078908081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082P03AtanP4 : Rat := ((23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082P03AtanP5 : Rat := ((284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082P03AtanP6 : Rat := ((3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082P03AtanH6_exact : hsum (-q11EdgeS003G012082P03AtanDown ^ 2) 6 0 = q11EdgeS003G012082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge8 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (-12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P03AtanH5_exact : hsum (-q11EdgeS003G012082P03AtanDown ^ 2) 5 1 = q11EdgeS003G012082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge8 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (-12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12325998019577483119761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH6)) = q11EdgeS003G012082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P03AtanDown ^ 2) 5 0 q11EdgeS003G012082P03AtanH6 q11EdgeS003G012082P03AtanH5 q11EdgeS003G012082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_296e8ad9fd674164 : q11EdgeS003G012082P03AtanH4 = N3.frac (13187250033584723573690087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanH4_exact : hsum (-q11EdgeS003G012082P03AtanDown ^ 2) 4 2 = q11EdgeS003G012082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge8 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (-12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P03AtanH4 = N3.frac (13187250033584723573690087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_296e8ad9fd674164
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12325998019577483119761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12325998019577483119761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH5) = N3.frac (-12325998019577483119761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12325998019577483119761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187250033584723573690087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH5)) = N3.frac (13187250033584723573690087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187250033584723573690087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187250033584723573690087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH5)) = q11EdgeS003G012082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P03AtanDown ^ 2) 4 1 q11EdgeS003G012082P03AtanH5 q11EdgeS003G012082P03AtanH4 q11EdgeS003G012082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5bc7095fc15a3a48 : q11EdgeS003G012082P03AtanH3 = N3.frac (15950093330130657788718421349040993100888809465575) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanH3_exact : hsum (-q11EdgeS003G012082P03AtanDown ^ 2) 3 3 = q11EdgeS003G012082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge8 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (-12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P03AtanH3 = N3.frac (15950093330130657788718421349040993100888809465575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bc7095fc15a3a48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P03AtanH4 = N3.frac (13187250033584723573690087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_296e8ad9fd674164
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12325998019577483119761 : Int) * (13187250033584723573690087 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18060668644182044503158830119731445046635501023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH4) = N3.frac (-18060668644182044503158830119731445046635501023) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18060668644182044503158830119731445046635501023 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15950093330130657788718421349040993100888809465575 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH4)) = N3.frac (15950093330130657788718421349040993100888809465575) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15950093330130657788718421349040993100888809465575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15950093330130657788718421349040993100888809465575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH4)) = q11EdgeS003G012082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P03AtanDown ^ 2) 3 2 q11EdgeS003G012082P03AtanH4 q11EdgeS003G012082P03AtanH3 q11EdgeS003G012082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c556dc17c7d1b908 : q11EdgeS003G012082P03AtanH2 = N3.frac (135064219893939260825055541796911391838406443901356035546323285708873084877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanH2_exact : hsum (-q11EdgeS003G012082P03AtanDown ^ 2) 2 4 = q11EdgeS003G012082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge8 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (-12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P03AtanH2 = N3.frac (135064219893939260825055541796911391838406443901356035546323285708873084877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c556dc17c7d1b908
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P03AtanH3 = N3.frac (15950093330130657788718421349040993100888809465575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bc7095fc15a3a48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12325998019577483119761 : Int) * (15950093330130657788718421349040993100888809465575 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-196600818799266510571673152058666776061963231613324845808078358131727575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH3) = N3.frac (-196600818799266510571673152058666776061963231613324845808078358131727575) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-196600818799266510571673152058666776061963231613324845808078358131727575 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135064219893939260825055541796911391838406443901356035546323285708873084877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH3)) = N3.frac (135064219893939260825055541796911391838406443901356035546323285708873084877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135064219893939260825055541796911391838406443901356035546323285708873084877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135064219893939260825055541796911391838406443901356035546323285708873084877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH3)) = q11EdgeS003G012082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P03AtanDown ^ 2) 2 3 q11EdgeS003G012082P03AtanH3 q11EdgeS003G012082P03AtanH2 q11EdgeS003G012082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c09a4b82fcb61eb2 : q11EdgeS003G012082P03AtanH1 = N3.frac (817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanH1_exact : hsum (-q11EdgeS003G012082P03AtanDown ^ 2) 1 5 = q11EdgeS003G012082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge8 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (-12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P03AtanH1 = N3.frac (817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c09a4b82fcb61eb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P03AtanH2 = N3.frac (135064219893939260825055541796911391838406443901356035546323285708873084877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c556dc17c7d1b908
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12325998019577483119761 : Int) * (135064219893939260825055541796911391838406443901356035546323285708873084877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1664801306928473026108396678630796881231713118077872791960555317926838237980561034117374108954397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH2) = N3.frac (-1664801306928473026108396678630796881231713118077872791960555317926838237980561034117374108954397) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1664801306928473026108396678630796881231713118077872791960555317926838237980561034117374108954397 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH2)) = N3.frac (817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH2)) = q11EdgeS003G012082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P03AtanDown ^ 2) 1 4 q11EdgeS003G012082P03AtanH2 q11EdgeS003G012082P03AtanH1 q11EdgeS003G012082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c15d819af0d7ee2a : q11EdgeS003G012082P03AtanH0 = N3.frac (990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanH0_exact : hsum (-q11EdgeS003G012082P03AtanDown ^ 2) 0 6 = q11EdgeS003G012082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge8 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (-12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P03AtanH0 = N3.frac (990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c15d819af0d7ee2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P03AtanH1 = N3.frac (817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c09a4b82fcb61eb2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12325998019577483119761 : Int) * (817360604908764962643758166839385173478346101753077698053729353057774079711604928656488281143718569 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3358261732462030185792007962859446409370698625530737212060742740569258294559778014118896398077014272892308626478235514003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH1) = N3.frac (-3358261732462030185792007962859446409370698625530737212060742740569258294559778014118896398077014272892308626478235514003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3358261732462030185792007962859446409370698625530737212060742740569258294559778014118896398077014272892308626478235514003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH1)) = N3.frac (990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P03AtanDown ^ 2)) * q11EdgeS003G012082P03AtanH1)) = q11EdgeS003G012082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P03AtanDown ^ 2) 0 5 q11EdgeS003G012082P03AtanH1 q11EdgeS003G012082P03AtanH0 q11EdgeS003G012082P03AtanH1_exact hBridge33
theorem q11EdgeS003G012082P03AtanP0_exact : (q11EdgeS003G012082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a093b7c518462bc : q11EdgeS003G012082P03AtanP1 = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanP1_exact : (q11EdgeS003G012082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P03AtanP1 = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a093b7c518462bc
  have hBridge2 : q11EdgeS003G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge10 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12325998019577483119761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P03AtanP0 * (q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12325998019577483119761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12325998019577483119761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P03AtanP0 * (q11EdgeS003G012082P03AtanDown ^ 2)) = q11EdgeS003G012082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03AtanDown ^ 2) 0 q11EdgeS003G012082P03AtanP0 q11EdgeS003G012082P03AtanP1 q11EdgeS003G012082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_61aca01fedf6da3d : q11EdgeS003G012082P03AtanP2 = N3.frac (151930227178628035941693538260526897468697121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanP2_exact : (q11EdgeS003G012082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P03AtanP2 = N3.frac (151930227178628035941693538260526897468697121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61aca01fedf6da3d
  have hBridge2 : q11EdgeS003G012082P03AtanP1 = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a093b7c518462bc
  have hBridge3 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge10 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12325998019577483119761 : Int) * (12325998019577483119761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (151930227178628035941693538260526897468697121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P03AtanP1 * (q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (151930227178628035941693538260526897468697121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151930227178628035941693538260526897468697121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (151930227178628035941693538260526897468697121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P03AtanP1 * (q11EdgeS003G012082P03AtanDown ^ 2)) = q11EdgeS003G012082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03AtanDown ^ 2) 1 q11EdgeS003G012082P03AtanP1 q11EdgeS003G012082P03AtanP2 q11EdgeS003G012082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_394f8ad1bc6b6260 : q11EdgeS003G012082P03AtanP3 = N3.frac (1872691679317726271732286943323744466063840517906880686275078908081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanP3_exact : (q11EdgeS003G012082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P03AtanP3 = N3.frac (1872691679317726271732286943323744466063840517906880686275078908081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_394f8ad1bc6b6260
  have hBridge2 : q11EdgeS003G012082P03AtanP2 = N3.frac (151930227178628035941693538260526897468697121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61aca01fedf6da3d
  have hBridge3 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge10 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151930227178628035941693538260526897468697121 : Int) * (12325998019577483119761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1872691679317726271732286943323744466063840517906880686275078908081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P03AtanP2 * (q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (1872691679317726271732286943323744466063840517906880686275078908081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1872691679317726271732286943323744466063840517906880686275078908081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1872691679317726271732286943323744466063840517906880686275078908081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P03AtanP2 * (q11EdgeS003G012082P03AtanDown ^ 2)) = q11EdgeS003G012082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03AtanDown ^ 2) 2 q11EdgeS003G012082P03AtanP2 q11EdgeS003G012082P03AtanP3 q11EdgeS003G012082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9ac1152d39a9390 : q11EdgeS003G012082P03AtanP4 = N3.frac (23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanP4_exact : (q11EdgeS003G012082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P03AtanP4 = N3.frac (23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9ac1152d39a9390
  have hBridge2 : q11EdgeS003G012082P03AtanP3 = N3.frac (1872691679317726271732286943323744466063840517906880686275078908081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_394f8ad1bc6b6260
  have hBridge3 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge10 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1872691679317726271732286943323744466063840517906880686275078908081 : Int) * (12325998019577483119761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P03AtanP3 * (q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P03AtanP3 * (q11EdgeS003G012082P03AtanDown ^ 2)) = q11EdgeS003G012082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03AtanDown ^ 2) 3 q11EdgeS003G012082P03AtanP3 q11EdgeS003G012082P03AtanP4 q11EdgeS003G012082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_504d2c969e505265 : q11EdgeS003G012082P03AtanP5 = N3.frac (284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanP5_exact : (q11EdgeS003G012082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P03AtanP5 = N3.frac (284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_504d2c969e505265
  have hBridge2 : q11EdgeS003G012082P03AtanP4 = N3.frac (23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9ac1152d39a9390
  have hBridge3 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge10 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23082793930549525130279291289097031854186953496143051179570006554473218353604065233688641 : Int) * (12325998019577483119761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P03AtanP4 * (q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P03AtanP4 * (q11EdgeS003G012082P03AtanDown ^ 2)) = q11EdgeS003G012082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03AtanDown ^ 2) 4 q11EdgeS003G012082P03AtanP4 q11EdgeS003G012082P03AtanP5 q11EdgeS003G012082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_929ca2beeb47822f : q11EdgeS003G012082P03AtanP6 = N3.frac (3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanP6_exact : (q11EdgeS003G012082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P03AtanP6 = N3.frac (3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_929ca2beeb47822f
  have hBridge2 : q11EdgeS003G012082P03AtanP5 = N3.frac (284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_504d2c969e505265
  have hBridge3 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111022511319 : Int) * (-111022511319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12325998019577483119761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P03AtanDown ^ 2) = (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanDown) := pow_two q11EdgeS003G012082P03AtanDown
  have hBridge10 : (q11EdgeS003G012082P03AtanDown ^ 2) = N3.frac (12325998019577483119761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284518472274268594189027276683484726032368110968905449335092429338173483426658562105554400678124852922388334801 : Int) * (12325998019577483119761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P03AtanP5 * (q11EdgeS003G012082P03AtanDown ^ 2)) = N3.frac (3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P03AtanP5 * (q11EdgeS003G012082P03AtanDown ^ 2)) = q11EdgeS003G012082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P03AtanDown ^ 2) 5 q11EdgeS003G012082P03AtanP5 q11EdgeS003G012082P03AtanP6 q11EdgeS003G012082P03AtanP5_exact hBridge19
def q11EdgeS003G012082P03AtanSeries : QI := ⟨((-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319 : Rat) / (5005 * 2 ^ 520)), ((-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G012082P03AtanShifted : QI := ⟨((236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961 : Rat) / (477313995361328125 * 2 ^ 520)), ((236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G012082P03AtanPositive : QI := ⟨((2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G012082P03AtanValue : QI := ⟨((196049927291 : Rat) / 137438953472), ((784199709165 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9df82ac0cd697c75 : q11EdgeS003G012082P03AtanSeries.lo = N3.frac (-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06021bdc2780d088 : q11EdgeS003G012082P03AtanSeries.hi = N3.frac (-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanSeries_exact : atser q11EdgeS003G012082P03AtanRatio = q11EdgeS003G012082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P03AtanRatio q11EdgeS003G012082P03AtanDown q11EdgeS003G012082P03AtanUp q11EdgeS003G012082P03AtanH0 q11EdgeS003G012082P03AtanP6 q11EdgeS003G012082P03AtanSeries
    q11EdgeS003G012082P03AtanDown_exact q11EdgeS003G012082P03AtanUp_exact q11EdgeS003G012082P03AtanH0_exact q11EdgeS003G012082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P03AtanDown = N3.frac (-111022511319) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P03AtanUp = N3.frac (-55511255659) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082P03AtanH0 = N3.frac (990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c15d819af0d7ee2a
  have hBridge7 : q11EdgeS003G012082P03AtanP6 = N3.frac (3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_929ca2beeb47822f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-111022511319 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111022511318 rfl
  have hBridge11 : q11EdgeS003G012082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-111022511319 : Int) * (990807941330997776831736873258300125207566031613720315227743109527580076181924081918294564614776050829930412583029549435757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-110001985881375788603865342969749294061556116969274175533072357440350015750586548687972541533120150977916068574981738179542801595833483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanH0) = N3.frac (-110001985881375788603865342969749294061556116969274175533072357440350015750586548687972541533120150977916068574981738179542801595833483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082P03AtanDown) = N3.frac (111022511319) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-111022511319) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (111022511319 : Int) * (3506974125785845731646443332554340770584831558615665047291747914549686536986823636001123626735757122046131129558924852803035247102561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (389353074575499187511705091394606379384837643966116084683660753138387218340521539281791483745988926104401457771613989947795389599000040576387959 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082P03AtanDown) * q11EdgeS003G012082P03AtanP6) = N3.frac (389353074575499187511705091394606379384837643966116084683660753138387218340521539281791483745988926104401457771613989947795389599000040576387959) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (389353074575499187511705091394606379384837643966116084683660753138387218340521539281791483745988926104401457771613989947795389599000040576387959 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (389353074575499187511705091394606379384837643966116084683660753138387218340521539281791483745988926104401457771613989947795389599000040576387959 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082P03AtanDown) * q11EdgeS003G012082P03AtanP6) / (13 : Rat)) = N3.frac (389353074575499187511705091394606379384837643966116084683660753138387218340521539281791483745988926104401457771613989947795389599000040576387959) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-110001985881375788603865342969749294061556116969274175533072357440350015750586548687972541533120150977916068574981738179542801595833483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (389353074575499187511705091394606379384837643966116084683660753138387218340521539281791483745988926104401457771613989947795389599000040576387959 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanH0) - (((-q11EdgeS003G012082P03AtanDown) * q11EdgeS003G012082P03AtanP6) / (13 : Rat))) = N3.frac (-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-110001985881375788603865342969749294061556116969274175533072357440350015750586548687972541533120150977916068574981738179542801595833483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (389353074575499187511705091394606379384837643966116084683660753138387218340521539281791483745988926104401457771613989947795389599000040576387959 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1728795132231278293545408054007733113712324487554810628440289132746389942224765245272882413156793030246689021626017810727613610433216081460380714432818610618889 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanH0) + (((-q11EdgeS003G012082P03AtanDown) * q11EdgeS003G012082P03AtanP6) / (13 : Rat))) = N3.frac (-1728795132231278293545408054007733113712324487554810628440289132746389942224765245272882413156793030246689021626017810727613610433216081460380714432818610618889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-55511255659 : Int) * 1099511627776 - (-111022511319 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G012082P03AtanUp - q11EdgeS003G012082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1728795132231278293545408054007733113712324487554810628440289132746389942224765245272882413156793030246689021626017810727613610433216081460380714432818610618889 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanH0) + (((-q11EdgeS003G012082P03AtanDown) * q11EdgeS003G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P03AtanUp - q11EdgeS003G012082P03AtanDown)) = N3.frac (-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082P03AtanSeries.lo = N3.frac (-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9df82ac0cd697c75
  have hBridge53 : q11EdgeS003G012082P03AtanSeries.hi = N3.frac (-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06021bdc2780d088
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanH0) - (((-q11EdgeS003G012082P03AtanDown) * q11EdgeS003G012082P03AtanP6) / (13 : Rat))) = q11EdgeS003G012082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082P03AtanDown * q11EdgeS003G012082P03AtanH0) + (((-q11EdgeS003G012082P03AtanDown) * q11EdgeS003G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P03AtanUp - q11EdgeS003G012082P03AtanDown)) = q11EdgeS003G012082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7c914776c09448c5 : q11EdgeS003G012082P03AtanShifted.lo = N3.frac (236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db603e62471b4ab9 : q11EdgeS003G012082P03AtanShifted.hi = N3.frac (236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanShifted_exact : atanS q11EdgeS003G012082P03AtanReduced = q11EdgeS003G012082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P03AtanReduced q11EdgeS003G012082P03AtanRatio q11EdgeS003G012082P03AtanIndex q11EdgeS003G012082P03AtanSeries q11EdgeS003G012082P03AtanShifted
    q11EdgeS003G012082P03AtanIndex_exact q11EdgeS003G012082P03AtanRatio_exact q11EdgeS003G012082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082P03AtanSeries.lo = N3.frac (-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9df82ac0cd697c75
  have hBridge9 : q11EdgeS003G012082P03AtanSeries.hi = N3.frac (-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06021bdc2780d088
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1728795132231578095412831188382117126632698334466936953426143042131596361004681803431004614742040009689173433099118199850097753205475883910371944464062429347319 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G012082P03AtanSeries.lo) = N3.frac (236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1728795132215653942051076512889668219577209690194538894736250952136339861641840259720089486228090898200856244310362876937350970285624364342105876564860628288009 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G012082P03AtanSeries.hi) = N3.frac (236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082P03AtanShifted.lo = N3.frac (236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c914776c09448c5
  have hBridge21 : q11EdgeS003G012082P03AtanShifted.hi = N3.frac (236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db603e62471b4ab9
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G012082P03AtanSeries.lo) = q11EdgeS003G012082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G012082P03AtanSeries.hi) = q11EdgeS003G012082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c64a966b64572ab7 : q11EdgeS003G012082P03AtanPositive.lo = N3.frac (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f8174ef31134382 : q11EdgeS003G012082P03AtanPositive.hi = N3.frac (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P03AtanPositive_exact : atanP q11EdgeS003G012082P03AtanMagnitude = q11EdgeS003G012082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P03AtanMagnitude q11EdgeS003G012082P03AtanReduced q11EdgeS003G012082P03AtanShifted q11EdgeS003G012082P03AtanPositive
    q11EdgeS003G012082P03AtanReduced_exact q11EdgeS003G012082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P03AtanMagnitude = N3.frac (2214496769636039613399) (321891053337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (321891053337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321891053337499999999 rfl
  have hInt7 : (1 : Int) * 321891053337500000000 < (2214496769636039613399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892605716298539613398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P03AtanShifted.lo = N3.frac (236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c914776c09448c5
  have hBridge24 : q11EdgeS003G012082P03AtanShifted.hi = N3.frac (236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db603e62471b4ab9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (236485631342500583453381025054604003121000464354507238173897409508244016277116590897840383274536491295898041928488499799644226600419615941698928027271690041098447787057174087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P03AtanShifted.hi) = N3.frac (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (236485631340981937842942393254772363957127453931628931618881310181874373739345286450271606939120233434837842210941473836775712448048602179917057810030366297126438794709739961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P03AtanShifted.lo) = N3.frac (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P03AtanPositive.lo = N3.frac (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c64a966b64572ab7
  have hBridge46 : q11EdgeS003G012082P03AtanPositive.hi = N3.frac (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f8174ef31134382
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P03AtanShifted.hi) = q11EdgeS003G012082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P03AtanShifted.lo) = q11EdgeS003G012082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P03AtanValue_exact : atanI q11EdgeS003G012082P03AtanArgument = q11EdgeS003G012082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P03AtanArgument q11EdgeS003G012082P03AtanMagnitude q11EdgeS003G012082P03AtanPositive q11EdgeS003G012082P03AtanValue
    q11EdgeS003G012082P03AtanMagnitude_exact q11EdgeS003G012082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P03AtanArgument = N3.frac (2214496769636039613399) (321891053337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (321891053337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321891053337499999999 rfl
  have hInt7 : (0 : Int) * 321891053337500000000 ≤ (2214496769636039613399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2214496769636039613399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P03AtanPositive.lo = N3.frac (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c64a966b64572ab7
  have hBridge10 : q11EdgeS003G012082P03AtanPositive.hi = N3.frac (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f8174ef31134382
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1568399418328 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1307573317249198149229654440653706396355433475981532880466473873901133013036961171588429438924923638005634728012724348372317864434277163915765948042791915030328577462766665728 rfl
  have hInt13 : (2337000255153110186543615489152662492093380959415706823813633960122046778632294703836449166469895436647066049849050732912603464006217283547979268859241081530399876627625716153 : Int) * 1099511627776 < ((1568399418328 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 330758682002820856711947002608506979328995868063021046669913455830981952063578443130647242284191392648384057393119467167795372466938475307424980015690772969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P03AtanPositive.lo) = N3.frac (1568399418328) 1099511627776 := root129_rdn_cert (1568399418328 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1568399418330 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1339009834152261787550734335594476415670680764858194852393306391012909220674534107639669313443384297499391384882315925852459690665805694140257217909366549379257458715938258943 rfl
  have hInt17 : (2337000255154628832162245780948754226286961977054896197247072206168639190805747944932678517630814392581721632972643334028742072085617516387461705260988483470487840260265563719 : Int) * 1099511627776 ≤ (1568399418330 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 299322165099757218390867107667736960013748579186359074743080938719205744426005507079407367765730733154627400523527889687653546235409945082933710149116138620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G012082P03AtanPositive.hi) = N3.frac (1568399418330) 1099511627776 := root129_rup_cert (1568399418330 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P03AtanValue.lo = N3.frac (196049927291) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G012082P03AtanValue.hi = N3.frac (784199709165) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568399418328 : Int) * 137438953472 = (196049927291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P03AtanPositive.lo) = q11EdgeS003G012082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568399418330 : Int) * 549755813888 = (784199709165 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P03AtanPositive.hi) = q11EdgeS003G012082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P03 : EV := ⟨⟨((-107184340161 : Rat) / 274877906944), ((-428737360635 : Rat) / 1099511627776)⟩, ⟨((313234291135 : Rat) / 549755813888), ((1252937164549 : Rat) / 2199023255552)⟩, ⟨((196049927291 : Rat) / 137438953472), ((784199709165 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G012082P03AtU_exact : edge q11EdgeS003G012082P03U q11EdgeS003G012082Y = q11EdgeS003G012082P03 := by
  refine q11Edge082_exact q11EdgeS003G012082P03U q11EdgeS003G012082Y q11EdgeS003G012082P03LogArgument q11EdgeS003G012082P03AtanArgument q11EdgeS003G012082P03LogValue q11EdgeS003G012082P03AtanValue q11EdgeS003G012082P03
    q11EdgeS003G012082P03LogArgument_exact q11EdgeS003G012082P03AtanArgument_exact q11EdgeS003G012082P03LogValue_exact q11EdgeS003G012082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P03U = N3.frac (2214496769636039613399) (1265806540717183161250) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (1265806540717183161250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265806540717183161249 rfl
  have hInt18 : (0 : Int) * 1265806540717183161250 ≤ (2214496769636039613399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2214496769636039613399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P03LogValue.lo = N3.frac (313234291135) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G012082P03LogValue.hi = N3.frac (1252937164549) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (313234291135 : Int) * (549755813888 : Int) = (313234291135 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.lo) = N3.frac (313234291135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1252937164549 : Int) * (2199023255552 : Int) = (1252937164549 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.hi) = N3.frac (1252937164549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P03AtanValue.lo = N3.frac (196049927291) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G012082P03AtanValue.hi = N3.frac (784199709165) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((313234291135 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-236521522753 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.lo) - (1 : Rat)) = N3.frac (-236521522753) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1265806540717183161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2214496769636039613399 : Int) * (-236521522753 : Int) * (695884505016728840039762493440000 : Int) = (-523776148085915542949360902167447 : Int) * 1265806540717183161250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.lo) - (1 : Rat))) = N3.frac (-523776148085915542949360902167447) (695884505016728840039762493440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1087319539088638812562128896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (196049927291 : Int) * (1087319539088638812562128896 : Int) = (394416985015251736773203125 : Int) * 1012645232573746529 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P03AtanValue.lo) = N3.frac (394416985015251736773203125) (1087319539088638812562128896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1087319539088638812562128896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-523776148085915542949360902167447 : Int) * 1087319539088638812562128896 + (394416985015251736773203125 : Int) * 695884505016728840039762493440000) * (695884505016728840039762493440000 : Int) = (-271349277676154431414510902167447 : Int) * 695884505016728840039762493440000 * 1087319539088638812562128896 := rfl
  have hBridge57 : ((q11EdgeS003G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P03AtanValue.lo)) = N3.frac (-271349277676154431414510902167447) (695884505016728840039762493440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1252937164549 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-946086091003 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.hi) - (1 : Rat)) = N3.frac (-946086091003) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1265806540717183161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2214496769636039613399 : Int) * (-946086091003 : Int) * (2783538020066915360159049973760000 : Int) = (-2095104592323731700870719252149197 : Int) * 1265806540717183161250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2095104592323731700870719252149197) (2783538020066915360159049973760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (784199709165 : Int) * (4349278156354555250248515584 : Int) = (1577667940063018766176171875 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P03AtanValue.hi) = N3.frac (1577667940063018766176171875) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (67891171221144277077049999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2095104592323731700870719252149197 : Int) * 4349278156354555250248515584 + (1577667940063018766176171875 : Int) * 2783538020066915360159049973760000) * (67891171221144277077049999360000 : Int) = (-26473100260570724158974859808517 : Int) * 2783538020066915360159049973760000 * 4349278156354555250248515584 := rfl
  have hBridge77 : ((q11EdgeS003G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P03AtanValue.hi)) = N3.frac (-26473100260570724158974859808517) (67891171221144277077049999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (695884505016728840039762493440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-428737360644 : Int) * 695884505016728840039762493440000 ≤ (-271349277676154431414510902167447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378322480758807221062026687152128 rfl
  have hInt80 : (-271349277676154431414510902167447 : Int) * 1099511627776 < ((-428737360644 : Int)+1) * 695884505016728840039762493440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317562024257921618977735806287871 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P03AtanValue.lo))) = N3.frac (-428737360644) 1099511627776 := root129_rdn_cert (-428737360644 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (67891171221144277077049999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-428737360635 : Int)-1) * 67891171221144277077049999360000 < (-26473100260570724158974859808517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62791758965156827087962854391807 rfl
  have hInt84 : (-26473100260570724158974859808517 : Int) * 1099511627776 ≤ (-428737360635 : Int) * 67891171221144277077049999360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5099412255987449989087144968192 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P03AtanValue.hi))) = N3.frac (-428737360635) 1099511627776 := root129_rup_cert (-428737360635 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P03.g.lo = N3.frac (-107184340161) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-428737360644 : Int) * 274877906944 = (-107184340161 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P03AtanValue.lo))) = q11EdgeS003G012082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P03.g.hi = N3.frac (-428737360635) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-428737360635 : Int) * 1099511627776 = (-428737360635 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P03AtanValue.hi))) = q11EdgeS003G012082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P03.l.lo = N3.frac (313234291135) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (313234291135 : Int) * 549755813888 = (313234291135 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.lo) = q11EdgeS003G012082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P03.l.hi = N3.frac (1252937164549) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1252937164549 : Int) * 2199023255552 = (1252937164549 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P03LogValue.hi) = q11EdgeS003G012082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P03.a.lo = N3.frac (196049927291) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (196049927291 : Int) * 137438953472 = (196049927291 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G012082P03AtanValue.lo = q11EdgeS003G012082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P03.a.hi = N3.frac (784199709165) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (784199709165 : Int) * 549755813888 = (784199709165 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G012082P03AtanValue.hi = q11EdgeS003G012082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P03_exact : edge (q11EdgeS003G012082X - pinnedEdge 3) q11EdgeS003G012082Y = q11EdgeS003G012082P03 := by
  rw [q11EdgeS003G012082P03U_exact]
  exact q11EdgeS003G012082P03AtU_exact

end Li2Lean.P0.Q11Data
end
