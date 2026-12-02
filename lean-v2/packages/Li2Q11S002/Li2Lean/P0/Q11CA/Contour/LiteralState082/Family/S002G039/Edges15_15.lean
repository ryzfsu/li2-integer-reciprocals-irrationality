/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G039.Coordinates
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
def q11EdgeS002G039082E2U : Rat := ((485293951412247348281 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082E2LogArgument : Rat := ((304732145957989883373691972626716113654961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082E2AtanArgument : Rat := ((485293951412247348281 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082E2U_exact : q11EdgeS002G039082X - 2 = q11EdgeS002G039082E2U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 1 - (2 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (485293951412247348281 : Int) * 1260559970508674845000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082X - (2 : Rat)) = N3.frac (485293951412247348281) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082E2U = N3.frac (485293951412247348281) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (485293951412247348281 : Int) * 1260559970508674845000 = (485293951412247348281 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X - (2 : Rat)) = q11EdgeS002G039082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082E2LogArgument_exact : q11EdgeS002G039082E2U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082E2LogArgument := by
  have hBridge1 : q11EdgeS002G039082E2U = N3.frac (485293951412247348281) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485293951412247348281 : Int) * (485293951412247348281 : Int) * (1589011439248831194964659397935774025000000 : Int) = (235510219277312690043066972626716113654961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082E2U * q11EdgeS002G039082E2U) = N3.frac (235510219277312690043066972626716113654961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2U ^ 2) = (q11EdgeS002G039082E2U * q11EdgeS002G039082E2U) := pow_two q11EdgeS002G039082E2U
  have hBridge8 : (q11EdgeS002G039082E2U ^ 2) = N3.frac (235510219277312690043066972626716113654961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt10 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52620120365000000 : Int) * (52620120365000000 : Int) * (63560457569953247798586375917430961 : Int) = (2768877067227087733225000000000000 : Int) * 252111994101734969 * 252111994101734969 := rfl
  have hBridge14 : (q11EdgeS002G039082Y * q11EdgeS002G039082Y) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G039082Y ^ 2) = (q11EdgeS002G039082Y * q11EdgeS002G039082Y) := pow_two q11EdgeS002G039082Y
  have hBridge16 : (q11EdgeS002G039082Y ^ 2) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := hBridge15.trans hBridge14
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((235510219277312690043066972626716113654961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (304732145957989883373691972626716113654961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082E2U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (304732145957989883373691972626716113654961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082E2LogArgument = N3.frac (304732145957989883373691972626716113654961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304732145957989883373691972626716113654961 : Int) * 1589011439248831194964659397935774025000000 = (304732145957989883373691972626716113654961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082E2U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082E2AtanArgument_exact : q11EdgeS002G039082E2U / q11EdgeS002G039082Y = q11EdgeS002G039082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G039082E2U = N3.frac (485293951412247348281) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (485293951412247348281 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (485293951412247348281 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082E2U / q11EdgeS002G039082Y) = N3.frac (485293951412247348281) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082E2AtanArgument = N3.frac (485293951412247348281) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (485293951412247348281 : Int) * 263100601825000000000 = (485293951412247348281 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082E2U / q11EdgeS002G039082Y) = q11EdgeS002G039082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082E2LogK : Int := -2
def q11EdgeS002G039082E2LogDown : Rat := ((26357310083 : Rat) / 34359738368)
def q11EdgeS002G039082E2LogUp : Rat := ((843433922657 : Rat) / 1099511627776)
def q11EdgeS002G039082E2LogY : Rat := ((-8002428285 : Rat) / 60717048451)
theorem q11EdgeS002G039082E2LogK_exact : logRed q11EdgeS002G039082E2LogArgument = q11EdgeS002G039082E2LogK := by
  have hBridge1 : q11EdgeS002G039082E2LogArgument = N3.frac (304732145957989883373691972626716113654961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-340681503229162105521570784387375764029359 : Int) * 304732145957989883373691972626716113654961 + (65334083193443436577701489333530006623440 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082E2LogArgument.num = (304732145957989883373691972626716113654961 : Int) ∧ q11EdgeS002G039082E2LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (-340681503229162105521570784387375764029359) (65334083193443436577701489333530006623440) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 304732145957989883373691972626716113654961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (304732145957989883373691972626716113654961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 304732145957989883373691972626716113654961 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589011439248831194964659397935774025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589011439248831194964659397935774025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589011439248831194964659397935774025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198626429906103899370582424741971753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (304732145957989883373691972626716113654961 : Int) * 8 * (198626429906103899370582424741971753125000 : Int) = (304732145957989883373691972626716113654961 : Int) * 1589011439248831194964659397935774025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G039082E2LogArgument / pow2z (-3 : Int)) = N3.frac (304732145957989883373691972626716113654961) (198626429906103899370582424741971753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (198626429906103899370582424741971753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198626429906103899370582424741971753124999 rfl
  have hInt42 : (4 : Int) * 198626429906103899370582424741971753125000 < (304732145957989883373691972626716113654961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119690718249554052638746218912261328464882 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G039082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G039082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 304732145957989883373691972626716113654961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G039082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G039082E2LogDown_exact : rdn (q11EdgeS002G039082E2LogArgument / pow2z q11EdgeS002G039082E2LogK) = q11EdgeS002G039082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G039082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G039082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G039082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G039082E2LogArgument = N3.frac (304732145957989883373691972626716113654961) (1589011439248831194964659397935774025000000) := rfl
  have hInt11 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (304732145957989883373691972626716113654961 : Int) * 4 * (397252859812207798741164849483943506250000 : Int) = (304732145957989883373691972626716113654961 : Int) * 1589011439248831194964659397935774025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082E2LogArgument / pow2z q11EdgeS002G039082E2LogK) = N3.frac (304732145957989883373691972626716113654961) (397252859812207798741164849483943506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (397252859812207798741164849483943506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (843433922656 : Int) * 397252859812207798741164849483943506250000 ≤ (304732145957989883373691972626716113654961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218592373092811494638779785878837327796736 rfl
  have hInt19 : (304732145957989883373691972626716113654961 : Int) * 1099511627776 < ((843433922656 : Int)+1) * 397252859812207798741164849483943506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178660486719396304102385063605106178453263 rfl
  have hBridge20 : (rdn (q11EdgeS002G039082E2LogArgument / pow2z q11EdgeS002G039082E2LogK)) = N3.frac (843433922656) 1099511627776 := root129_rdn_cert (843433922656 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G039082E2LogDown = N3.frac (26357310083) (34359738368) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (843433922656 : Int) * 34359738368 = (26357310083 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G039082E2LogArgument / pow2z q11EdgeS002G039082E2LogK)) = q11EdgeS002G039082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G039082E2LogUp_exact : rup (q11EdgeS002G039082E2LogArgument / pow2z q11EdgeS002G039082E2LogK) = q11EdgeS002G039082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G039082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G039082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G039082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G039082E2LogArgument = N3.frac (304732145957989883373691972626716113654961) (1589011439248831194964659397935774025000000) := rfl
  have hInt18 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (304732145957989883373691972626716113654961 : Int) * 4 * (397252859812207798741164849483943506250000 : Int) = (304732145957989883373691972626716113654961 : Int) * 1589011439248831194964659397935774025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G039082E2LogArgument / pow2z q11EdgeS002G039082E2LogK) = N3.frac (304732145957989883373691972626716113654961) (397252859812207798741164849483943506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (397252859812207798741164849483943506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((843433922657 : Int)-1) * 397252859812207798741164849483943506250000 < (304732145957989883373691972626716113654961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218592373092811494638779785878837327796735 rfl
  have hInt26 : (304732145957989883373691972626716113654961 : Int) * 1099511627776 ≤ (843433922657 : Int) * 397252859812207798741164849483943506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178660486719396304102385063605106178453264 rfl
  have hBridge27 : (rup (q11EdgeS002G039082E2LogArgument / pow2z q11EdgeS002G039082E2LogK)) = N3.frac (843433922657) 1099511627776 := root129_rup_cert (843433922657 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G039082E2LogUp = N3.frac (843433922657) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (843433922657 : Int) * 1099511627776 = (843433922657 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G039082E2LogArgument / pow2z q11EdgeS002G039082E2LogK)) = q11EdgeS002G039082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G039082E2LogY_exact : logCoordinate q11EdgeS002G039082E2LogDown = q11EdgeS002G039082E2LogY := by
  have hBridge1 : q11EdgeS002G039082E2LogDown = N3.frac (26357310083) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((26357310083 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-8002428285 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082E2LogDown - (1 : Rat)) = N3.frac (-8002428285) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((26357310083 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (60717048451 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082E2LogDown + (1 : Rat)) = N3.frac (60717048451) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8002428285 : Int) * 34359738368 * (60717048451 : Int) = (-8002428285 : Int) * 34359738368 * (60717048451 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082E2LogDown - (1 : Rat)) / (q11EdgeS002G039082E2LogDown + (1 : Rat))) = N3.frac (-8002428285) (60717048451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082E2LogDown = ((q11EdgeS002G039082E2LogDown - (1 : Rat)) / (q11EdgeS002G039082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082E2LogDown = N3.frac (-8002428285) (60717048451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt23 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8002428285 : Int) * 60717048451 = (-8002428285 : Int) * 60717048451 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082E2LogDown = q11EdgeS002G039082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082E2LogH0 : Rat := ((52738900355755492627165867693453296484785899884342975544351898009478874978118121574352367127120792544295577852 : Rat) / 52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077)
def q11EdgeS002G039082E2LogH1 : Rat := ((14372598899222158930601651040596580148529768239470631959002122862921554512794994949801997 : Rat) / 42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831)
def q11EdgeS002G039082E2LogH2 : Rat := ((3906456916528857672453206584069934572387028552736689906764187776352 : Rat) / 19289662964930417483362810932486357245550721703339505491657387607385)
def q11EdgeS002G039082E2LogH3 : Rat := ((151546497586879947146745071352017236062571111 : Rat) / 1046485781232005481718446181429893885978627677)
def q11EdgeS002G039082E2LogH4 : Rat := ((41128509424721008864436 : Rat) / 364969437287507068440699)
def q11EdgeS002G039082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082E2LogP1 : Rat := ((64038858456568041225 : Rat) / 3686559972601081499401)
def q11EdgeS002G039082E2LogP2 : Rat := ((4100975392420356127146218368033299500625 : Rat) / 13590724431584486775564236122466154363358801)
def q11EdgeS002G039082E2LogP3 : Rat := ((262621782689075764365034332095552175451074994824126913265625 : Rat) / 50103020688130954502241067357107421417014861567115598679629578201)
def q11EdgeS002G039082E2LogP4 : Rat := ((16817999169237293930782828699955289080044883821377839580024313816741874375390625 : Rat) / 184707790575267471161856180149716421881871273562013630673400747432097893072326264157601)
def q11EdgeS002G039082E2LogP5 : Rat := ((1077005468321465972360011963151858194149244529018437674621129666731748512964020123913368000478515625 : Rat) / 680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001)
def q11EdgeS002G039082E2LogP6 : Rat := ((68970200742788134815940238607483731865070674122774939554408487538934833049865509907719764560995803731226991601806640625 : Rat) / 2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401)
theorem q11EdgeS002G039082E2LogH6_exact : hsum (q11EdgeS002G039082E2LogY ^ 2) 6 0 = q11EdgeS002G039082E2LogH6 := by
  have hBridge1 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt2 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge6 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge8 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082E2LogH5_exact : hsum (q11EdgeS002G039082E2LogY ^ 2) 5 1 = q11EdgeS002G039082E2LogH5 := by
  have hBridge1 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt2 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge6 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge8 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64038858456568041225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3686559972601081499401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH6)) = q11EdgeS002G039082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 5 0 q11EdgeS002G039082E2LogH6 q11EdgeS002G039082E2LogH5 q11EdgeS002G039082E2LogH6_exact hBridge32
theorem q11EdgeS002G039082E2LogH4_exact : hsum (q11EdgeS002G039082E2LogY ^ 2) 4 2 = q11EdgeS002G039082E2LogH4 := by
  have hBridge1 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt2 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge6 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge8 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E2LogH4 = N3.frac (41128509424721008864436) (364969437287507068440699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40552159698611896493411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64038858456568041225 : Int) * (1 : Int) * (40552159698611896493411 : Int) = (64038858456568041225 : Int) * 3686559972601081499401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH5) = N3.frac (64038858456568041225) (40552159698611896493411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40552159698611896493411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364969437287507068440699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40552159698611896493411 + (64038858456568041225 : Int) * 9) * (364969437287507068440699 : Int) = (41128509424721008864436 : Int) * 9 * 40552159698611896493411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH5)) = N3.frac (41128509424721008864436) (364969437287507068440699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364969437287507068440699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364969437287507068440699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41128509424721008864436 : Int) * 364969437287507068440699 = (41128509424721008864436 : Int) * 364969437287507068440699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH5)) = q11EdgeS002G039082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 4 1 q11EdgeS002G039082E2LogH5 q11EdgeS002G039082E2LogH4 q11EdgeS002G039082E2LogH5_exact hBridge32
theorem q11EdgeS002G039082E2LogH3_exact : hsum (q11EdgeS002G039082E2LogY ^ 2) 3 3 = q11EdgeS002G039082E2LogH3 := by
  have hBridge1 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt2 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge6 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge8 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E2LogH3 = N3.frac (151546497586879947146745071352017236062571111) (1046485781232005481718446181429893885978627677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E2LogH4 = N3.frac (41128509424721008864436) (364969437287507068440699) := rfl
  have hInt19 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364969437287507068440699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149497968747429354531206597347127697996946811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64038858456568041225 : Int) * (41128509424721008864436 : Int) * (149497968747429354531206597347127697996946811 : Int) = (292646977064370373648353429269934009374900 : Int) * 3686559972601081499401 * 364969437287507068440699 := rfl
  have hBridge23 : ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH4) = N3.frac (292646977064370373648353429269934009374900) (149497968747429354531206597347127697996946811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149497968747429354531206597347127697996946811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1046485781232005481718446181429893885978627677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149497968747429354531206597347127697996946811 + (292646977064370373648353429269934009374900 : Int) * 7) * (1046485781232005481718446181429893885978627677 : Int) = (151546497586879947146745071352017236062571111 : Int) * 7 * 149497968747429354531206597347127697996946811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH4)) = N3.frac (151546497586879947146745071352017236062571111) (1046485781232005481718446181429893885978627677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1046485781232005481718446181429893885978627677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1046485781232005481718446181429893885978627677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151546497586879947146745071352017236062571111 : Int) * 1046485781232005481718446181429893885978627677 = (151546497586879947146745071352017236062571111 : Int) * 1046485781232005481718446181429893885978627677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH4)) = q11EdgeS002G039082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 3 2 q11EdgeS002G039082E2LogH4 q11EdgeS002G039082E2LogH3 q11EdgeS002G039082E2LogH4_exact hBridge32
theorem q11EdgeS002G039082E2LogH2_exact : hsum (q11EdgeS002G039082E2LogY ^ 2) 2 4 = q11EdgeS002G039082E2LogH2 := by
  have hBridge1 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt2 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge6 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge8 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E2LogH2 = N3.frac (3906456916528857672453206584069934572387028552736689906764187776352) (19289662964930417483362810932486357245550721703339505491657387607385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E2LogH3 = N3.frac (151546497586879947146745071352017236062571111) (1046485781232005481718446181429893885978627677) := rfl
  have hInt19 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1046485781232005481718446181429893885978627677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3857932592986083496672562186497271449110144340667901098331477521477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64038858456568041225 : Int) * (151546497586879947146745071352017236062571111 : Int) * (3857932592986083496672562186497271449110144340667901098331477521477 : Int) = (9704864708554835156128879514532624655376842413757761686542050975 : Int) * 3686559972601081499401 * 1046485781232005481718446181429893885978627677 := rfl
  have hBridge23 : ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH3) = N3.frac (9704864708554835156128879514532624655376842413757761686542050975) (3857932592986083496672562186497271449110144340667901098331477521477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3857932592986083496672562186497271449110144340667901098331477521477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19289662964930417483362810932486357245550721703339505491657387607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3857932592986083496672562186497271449110144340667901098331477521477 + (9704864708554835156128879514532624655376842413757761686542050975 : Int) * 5) * (19289662964930417483362810932486357245550721703339505491657387607385 : Int) = (3906456916528857672453206584069934572387028552736689906764187776352 : Int) * 5 * 3857932592986083496672562186497271449110144340667901098331477521477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH3)) = N3.frac (3906456916528857672453206584069934572387028552736689906764187776352) (19289662964930417483362810932486357245550721703339505491657387607385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19289662964930417483362810932486357245550721703339505491657387607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19289662964930417483362810932486357245550721703339505491657387607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3906456916528857672453206584069934572387028552736689906764187776352 : Int) * 19289662964930417483362810932486357245550721703339505491657387607385 = (3906456916528857672453206584069934572387028552736689906764187776352 : Int) * 19289662964930417483362810932486357245550721703339505491657387607385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH3)) = q11EdgeS002G039082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 2 3 q11EdgeS002G039082E2LogH3 q11EdgeS002G039082E2LogH2 q11EdgeS002G039082E2LogH3_exact hBridge32
theorem q11EdgeS002G039082E2LogH1_exact : hsum (q11EdgeS002G039082E2LogY ^ 2) 1 5 = q11EdgeS002G039082E2LogH1 := by
  have hBridge1 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt2 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge6 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge8 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E2LogH1 = N3.frac (14372598899222158930601651040596580148529768239470631959002122862921554512794994949801997) (42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E2LogH2 = N3.frac (3906456916528857672453206584069934572387028552736689906764187776352) (19289662964930417483362810932486357245550721703339505491657387607385) := rfl
  have hInt19 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19289662964930417483362810932486357245550721703339505491657387607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14222499874295595279462925871528164484904088064275049561851857552271537766569122340135277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64038858456568041225 : Int) * (3906456916528857672453206584069934572387028552736689906764187776352 : Int) * (14222499874295595279462925871528164484904088064275049561851857552271537766569122340135277 : Int) = (50033008308854550379575056356138554541893391731860799050088436883338915408624203222240 : Int) * 3686559972601081499401 * 19289662964930417483362810932486357245550721703339505491657387607385 := rfl
  have hBridge23 : ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH2) = N3.frac (50033008308854550379575056356138554541893391731860799050088436883338915408624203222240) (14222499874295595279462925871528164484904088064275049561851857552271537766569122340135277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14222499874295595279462925871528164484904088064275049561851857552271537766569122340135277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14222499874295595279462925871528164484904088064275049561851857552271537766569122340135277 + (50033008308854550379575056356138554541893391731860799050088436883338915408624203222240 : Int) * 3) * (42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831 : Int) = (14372598899222158930601651040596580148529768239470631959002122862921554512794994949801997 : Int) * 3 * 14222499874295595279462925871528164484904088064275049561851857552271537766569122340135277 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH2)) = N3.frac (14372598899222158930601651040596580148529768239470631959002122862921554512794994949801997) (42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14372598899222158930601651040596580148529768239470631959002122862921554512794994949801997 : Int) * 42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831 = (14372598899222158930601651040596580148529768239470631959002122862921554512794994949801997 : Int) * 42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH2)) = q11EdgeS002G039082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 1 4 q11EdgeS002G039082E2LogH2 q11EdgeS002G039082E2LogH1 q11EdgeS002G039082E2LogH2_exact hBridge32
theorem q11EdgeS002G039082E2LogH0_exact : hsum (q11EdgeS002G039082E2LogY ^ 2) 0 6 = q11EdgeS002G039082E2LogH0 := by
  have hBridge1 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt2 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge6 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge8 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082E2LogH0 = N3.frac (52738900355755492627165867693453296484785899884342975544351898009478874978118121574352367127120792544295577852) (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082E2LogH1 = N3.frac (14372598899222158930601651040596580148529768239470631959002122862921554512794994949801997) (42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831) := rfl
  have hInt19 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64038858456568041225 : Int) * (14372598899222158930601651040596580148529768239470631959002122862921554512794994949801997 : Int) * (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 : Int) = (306801608853437824313561088204917719257826763636108547963707310717223545241673729813319086071430323961108775 : Int) * 3686559972601081499401 * 42667499622886785838388777614584493454712264192825148685555572656814613299707367020405831 := rfl
  have hBridge23 : ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH1) = N3.frac (306801608853437824313561088204917719257826763636108547963707310717223545241673729813319086071430323961108775) (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 + (306801608853437824313561088204917719257826763636108547963707310717223545241673729813319086071430323961108775 : Int) * 1) * (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 : Int) = (52738900355755492627165867693453296484785899884342975544351898009478874978118121574352367127120792544295577852 : Int) * 1 * 52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH1)) = N3.frac (52738900355755492627165867693453296484785899884342975544351898009478874978118121574352367127120792544295577852) (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52738900355755492627165867693453296484785899884342975544351898009478874978118121574352367127120792544295577852 : Int) * 52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 = (52738900355755492627165867693453296484785899884342975544351898009478874978118121574352367127120792544295577852 : Int) * 52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082E2LogY ^ 2) * q11EdgeS002G039082E2LogH1)) = q11EdgeS002G039082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 0 5 q11EdgeS002G039082E2LogH1 q11EdgeS002G039082E2LogH0 q11EdgeS002G039082E2LogH1_exact hBridge32
theorem q11EdgeS002G039082E2LogP0_exact : (q11EdgeS002G039082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082E2LogP0 := by
  have hBridge1 : q11EdgeS002G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082E2LogP1_exact : (q11EdgeS002G039082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082E2LogP1 := by
  have hBridge1 : q11EdgeS002G039082E2LogP1 = N3.frac (64038858456568041225) (3686559972601081499401) := rfl
  have hBridge2 : q11EdgeS002G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt4 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge8 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge10 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (64038858456568041225 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 1 * 3686559972601081499401 := rfl
  have hBridge15 : (q11EdgeS002G039082E2LogP0 * (q11EdgeS002G039082E2LogY ^ 2)) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64038858456568041225 : Int) * 3686559972601081499401 = (64038858456568041225 : Int) * 3686559972601081499401 := rfl
  have hBridge19 : (q11EdgeS002G039082E2LogP0 * (q11EdgeS002G039082E2LogY ^ 2)) = q11EdgeS002G039082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 0 q11EdgeS002G039082E2LogP0 q11EdgeS002G039082E2LogP1 q11EdgeS002G039082E2LogP0_exact hBridge19
theorem q11EdgeS002G039082E2LogP2_exact : (q11EdgeS002G039082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082E2LogP2 := by
  have hBridge1 : q11EdgeS002G039082E2LogP2 = N3.frac (4100975392420356127146218368033299500625) (13590724431584486775564236122466154363358801) := rfl
  have hBridge2 : q11EdgeS002G039082E2LogP1 = N3.frac (64038858456568041225) (3686559972601081499401) := rfl
  have hBridge3 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt4 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge8 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge10 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge9.trans hBridge8
  have hInt11 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13590724431584486775564236122466154363358801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64038858456568041225 : Int) * (64038858456568041225 : Int) * (13590724431584486775564236122466154363358801 : Int) = (4100975392420356127146218368033299500625 : Int) * 3686559972601081499401 * 3686559972601081499401 := rfl
  have hBridge15 : (q11EdgeS002G039082E2LogP1 * (q11EdgeS002G039082E2LogY ^ 2)) = N3.frac (4100975392420356127146218368033299500625) (13590724431584486775564236122466154363358801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13590724431584486775564236122466154363358801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13590724431584486775564236122466154363358801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4100975392420356127146218368033299500625 : Int) * 13590724431584486775564236122466154363358801 = (4100975392420356127146218368033299500625 : Int) * 13590724431584486775564236122466154363358801 := rfl
  have hBridge19 : (q11EdgeS002G039082E2LogP1 * (q11EdgeS002G039082E2LogY ^ 2)) = q11EdgeS002G039082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 1 q11EdgeS002G039082E2LogP1 q11EdgeS002G039082E2LogP2 q11EdgeS002G039082E2LogP1_exact hBridge19
theorem q11EdgeS002G039082E2LogP3_exact : (q11EdgeS002G039082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082E2LogP3 := by
  have hBridge1 : q11EdgeS002G039082E2LogP3 = N3.frac (262621782689075764365034332095552175451074994824126913265625) (50103020688130954502241067357107421417014861567115598679629578201) := rfl
  have hBridge2 : q11EdgeS002G039082E2LogP2 = N3.frac (4100975392420356127146218368033299500625) (13590724431584486775564236122466154363358801) := rfl
  have hBridge3 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt4 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge8 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge10 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge9.trans hBridge8
  have hInt11 : (13590724431584486775564236122466154363358801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50103020688130954502241067357107421417014861567115598679629578201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4100975392420356127146218368033299500625 : Int) * (64038858456568041225 : Int) * (50103020688130954502241067357107421417014861567115598679629578201 : Int) = (262621782689075764365034332095552175451074994824126913265625 : Int) * 13590724431584486775564236122466154363358801 * 3686559972601081499401 := rfl
  have hBridge15 : (q11EdgeS002G039082E2LogP2 * (q11EdgeS002G039082E2LogY ^ 2)) = N3.frac (262621782689075764365034332095552175451074994824126913265625) (50103020688130954502241067357107421417014861567115598679629578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50103020688130954502241067357107421417014861567115598679629578201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50103020688130954502241067357107421417014861567115598679629578201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (262621782689075764365034332095552175451074994824126913265625 : Int) * 50103020688130954502241067357107421417014861567115598679629578201 = (262621782689075764365034332095552175451074994824126913265625 : Int) * 50103020688130954502241067357107421417014861567115598679629578201 := rfl
  have hBridge19 : (q11EdgeS002G039082E2LogP2 * (q11EdgeS002G039082E2LogY ^ 2)) = q11EdgeS002G039082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 2 q11EdgeS002G039082E2LogP2 q11EdgeS002G039082E2LogP3 q11EdgeS002G039082E2LogP2_exact hBridge19
theorem q11EdgeS002G039082E2LogP4_exact : (q11EdgeS002G039082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082E2LogP4 := by
  have hBridge1 : q11EdgeS002G039082E2LogP4 = N3.frac (16817999169237293930782828699955289080044883821377839580024313816741874375390625) (184707790575267471161856180149716421881871273562013630673400747432097893072326264157601) := rfl
  have hBridge2 : q11EdgeS002G039082E2LogP3 = N3.frac (262621782689075764365034332095552175451074994824126913265625) (50103020688130954502241067357107421417014861567115598679629578201) := rfl
  have hBridge3 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt4 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge8 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge10 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge9.trans hBridge8
  have hInt11 : (50103020688130954502241067357107421417014861567115598679629578201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184707790575267471161856180149716421881871273562013630673400747432097893072326264157601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (262621782689075764365034332095552175451074994824126913265625 : Int) * (64038858456568041225 : Int) * (184707790575267471161856180149716421881871273562013630673400747432097893072326264157601 : Int) = (16817999169237293930782828699955289080044883821377839580024313816741874375390625 : Int) * 50103020688130954502241067357107421417014861567115598679629578201 * 3686559972601081499401 := rfl
  have hBridge15 : (q11EdgeS002G039082E2LogP3 * (q11EdgeS002G039082E2LogY ^ 2)) = N3.frac (16817999169237293930782828699955289080044883821377839580024313816741874375390625) (184707790575267471161856180149716421881871273562013630673400747432097893072326264157601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184707790575267471161856180149716421881871273562013630673400747432097893072326264157601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184707790575267471161856180149716421881871273562013630673400747432097893072326264157601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16817999169237293930782828699955289080044883821377839580024313816741874375390625 : Int) * 184707790575267471161856180149716421881871273562013630673400747432097893072326264157601 = (16817999169237293930782828699955289080044883821377839580024313816741874375390625 : Int) * 184707790575267471161856180149716421881871273562013630673400747432097893072326264157601 := rfl
  have hBridge19 : (q11EdgeS002G039082E2LogP3 * (q11EdgeS002G039082E2LogY ^ 2)) = q11EdgeS002G039082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 3 q11EdgeS002G039082E2LogP3 q11EdgeS002G039082E2LogP4 q11EdgeS002G039082E2LogP3_exact hBridge19
theorem q11EdgeS002G039082E2LogP5_exact : (q11EdgeS002G039082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082E2LogP5 := by
  have hBridge1 : q11EdgeS002G039082E2LogP5 = N3.frac (1077005468321465972360011963151858194149244529018437674621129666731748512964020123913368000478515625) (680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001) := rfl
  have hBridge2 : q11EdgeS002G039082E2LogP4 = N3.frac (16817999169237293930782828699955289080044883821377839580024313816741874375390625) (184707790575267471161856180149716421881871273562013630673400747432097893072326264157601) := rfl
  have hBridge3 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt4 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge8 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge10 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge9.trans hBridge8
  have hInt11 : (184707790575267471161856180149716421881871273562013630673400747432097893072326264157601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16817999169237293930782828699955289080044883821377839580024313816741874375390625 : Int) * (64038858456568041225 : Int) * (680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001 : Int) = (1077005468321465972360011963151858194149244529018437674621129666731748512964020123913368000478515625 : Int) * 184707790575267471161856180149716421881871273562013630673400747432097893072326264157601 * 3686559972601081499401 := rfl
  have hBridge15 : (q11EdgeS002G039082E2LogP4 * (q11EdgeS002G039082E2LogY ^ 2)) = N3.frac (1077005468321465972360011963151858194149244529018437674621129666731748512964020123913368000478515625) (680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1077005468321465972360011963151858194149244529018437674621129666731748512964020123913368000478515625 : Int) * 680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001 = (1077005468321465972360011963151858194149244529018437674621129666731748512964020123913368000478515625 : Int) * 680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001 := rfl
  have hBridge19 : (q11EdgeS002G039082E2LogP4 * (q11EdgeS002G039082E2LogY ^ 2)) = q11EdgeS002G039082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 4 q11EdgeS002G039082E2LogP4 q11EdgeS002G039082E2LogP5 q11EdgeS002G039082E2LogP4_exact hBridge19
theorem q11EdgeS002G039082E2LogP6_exact : (q11EdgeS002G039082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082E2LogP6 := by
  have hBridge1 : q11EdgeS002G039082E2LogP6 = N3.frac (68970200742788134815940238607483731865070674122774939554408487538934833049865509907719764560995803731226991601806640625) (2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401) := rfl
  have hBridge2 : q11EdgeS002G039082E2LogP5 = N3.frac (1077005468321465972360011963151858194149244529018437674621129666731748512964020123913368000478515625) (680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001) := rfl
  have hBridge3 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hInt4 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge8 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge10 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge9.trans hBridge8
  have hInt11 : (680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1077005468321465972360011963151858194149244529018437674621129666731748512964020123913368000478515625 : Int) * (64038858456568041225 : Int) * (2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401 : Int) = (68970200742788134815940238607483731865070674122774939554408487538934833049865509907719764560995803731226991601806640625 : Int) * 680936347362364348088990994873355568383481469100089181771275203880021447180213608370636987546095613251097001 * 3686559972601081499401 := rfl
  have hBridge15 : (q11EdgeS002G039082E2LogP5 * (q11EdgeS002G039082E2LogY ^ 2)) = N3.frac (68970200742788134815940238607483731865070674122774939554408487538934833049865509907719764560995803731226991601806640625) (2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68970200742788134815940238607483731865070674122774939554408487538934833049865509907719764560995803731226991601806640625 : Int) * 2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401 = (68970200742788134815940238607483731865070674122774939554408487538934833049865509907719764560995803731226991601806640625 : Int) * 2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401 := rfl
  have hBridge19 : (q11EdgeS002G039082E2LogP5 * (q11EdgeS002G039082E2LogY ^ 2)) = q11EdgeS002G039082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2LogY ^ 2) 5 q11EdgeS002G039082E2LogP5 q11EdgeS002G039082E2LogP6 q11EdgeS002G039082E2LogP5_exact hBridge19
def q11EdgeS002G039082E2LogPositive : QI := ⟨((-453942772163 : Rat) / 274877906944), ((-1815771088633 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082E2LogPositive_exact : logPos q11EdgeS002G039082E2LogArgument q11EdgeS002G039082E2LogK = q11EdgeS002G039082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082E2LogArgument q11EdgeS002G039082E2LogK q11EdgeS002G039082E2LogDown q11EdgeS002G039082E2LogUp q11EdgeS002G039082E2LogY q11EdgeS002G039082E2LogH0 q11EdgeS002G039082E2LogP6 q11EdgeS002G039082E2LogPositive
    q11EdgeS002G039082E2LogDown_exact q11EdgeS002G039082E2LogUp_exact q11EdgeS002G039082E2LogY_exact q11EdgeS002G039082E2LogH0_exact q11EdgeS002G039082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E2LogDown = N3.frac (26357310083) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G039082E2LogUp = N3.frac (843433922657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082E2LogY = N3.frac (-8002428285) (60717048451) := rfl
  have hBridge7 : q11EdgeS002G039082E2LogH0 = N3.frac (52738900355755492627165867693453296484785899884342975544351898009478874978118121574352367127120792544295577852) (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077) := rfl
  have hBridge8 : q11EdgeS002G039082E2LogP6 = N3.frac (68970200742788134815940238607483731865070674122774939554408487538934833049865509907719764560995803731226991601806640625) (2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (26357310083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26357310082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (60717048451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60717048450 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8002428285 : Int) * 1 < (0 : Int) * 60717048451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8002428284 rfl
  have hBridge16 : q11EdgeS002G039082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082E2LogY) = N3.frac (8002428285) (60717048451) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8002428285) (60717048451))
  have hInt18 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8002428285 : Int) * (52738900355755492627165867693453296484785899884342975544351898009478874978118121574352367127120792544295577852 : Int) * (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 : Int) = (-422039267926694316743741099016658369116341757403644456137184900624488947234871212157666113254775620868088047603264343820 : Int) * 60717048451 * 52432098746902054802852306605248378765528073120706866996388190698761651432876447844539048041049362220334469077 := rfl
  have hBridge22 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0) = N3.frac (-422039267926694316743741099016658369116341757403644456137184900624488947234871212157666113254775620868088047603264343820) (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-422039267926694316743741099016658369116341757403644456137184900624488947234871212157666113254775620868088047603264343820 : Int) * (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 : Int) = (-844078535853388633487482198033316738232683514807288912274369801248977894469742424315332226509551241736176095206528687640 : Int) * 1 * 3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) = N3.frac (-844078535853388633487482198033316738232683514807288912274369801248977894469742424315332226509551241736176095206528687640) (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152418776744724439397317749809666680561059715725256215751004471155240207998173227474710830339659133726602383168909371778768426659448197024851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8002428285 : Int) * (68970200742788134815940238607483731865070674122774939554408487538934833049865509907719764560995803731226991601806640625 : Int) * (152418776744724439397317749809666680561059715725256215751004471155240207998173227474710830339659133726602383168909371778768426659448197024851 : Int) = (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125 : Int) * 60717048451 * 2510312682075278425613959029394366443905514799136299270355395081542123494256103023407995177608985677711963903792121961669174396401 := rfl
  have hBridge32 : ((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) = N3.frac (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125) (152418776744724439397317749809666680561059715725256215751004471155240207998173227474710830339659133726602383168909371778768426659448197024851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (60717048451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8002428285 : Int) * (-8002428285 : Int) * (3686559972601081499401 : Int) = (64038858456568041225 : Int) * 60717048451 * 60717048451 := rfl
  have hBridge37 : (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) = N3.frac (64038858456568041225) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082E2LogY ^ 2) = (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogY) := pow_two q11EdgeS002G039082E2LogY
  have hBridge39 : (q11EdgeS002G039082E2LogY ^ 2) = N3.frac (64038858456568041225) (3686559972601081499401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3686559972601081499401 - (64038858456568041225 : Int) * 1) * (3686559972601081499401 : Int) = (3622521114144513458176 : Int) * 1 * 3686559972601081499401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2)) = N3.frac (3622521114144513458176) (3686559972601081499401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (152418776744724439397317749809666680561059715725256215751004471155240207998173227474710830339659133726602383168909371778768426659448197024851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3686559972601081499401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (149771125670926256550174696019917983595545911735051156327591454849456310936028847559833522181773899971859063503914085937279340080957411557376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3622521114144513458176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125 : Int) * 3686559972601081499401 * (149771125670926256550174696019917983595545911735051156327591454849456310936028847559833522181773899971859063503914085937279340080957411557376 : Int) = (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125 : Int) * 152418776744724439397317749809666680561059715725256215751004471155240207998173227474710830339659133726602383168909371778768426659448197024851 * (3622521114144513458176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))) = N3.frac (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125) (149771125670926256550174696019917983595545911735051156327591454849456310936028847559833522181773899971859063503914085937279340080957411557376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (149771125670926256550174696019917983595545911735051156327591454849456310936028847559833522181773899971859063503914085937279340080957411557376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125 : Int) * (74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688 : Int) = (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125 : Int) * 1 * 149771125670926256550174696019917983595545911735051156327591454849456310936028847559833522181773899971859063503914085937279340080957411557376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2)))) = N3.frac (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125) (74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G039082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G039082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G039082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G039082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((843433922657 : Int) * 34359738368 - (26357310083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS002G039082E2LogUp - q11EdgeS002G039082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (843433922656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (26357310083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (843433922656 : Int) = (1 : Int) * 1099511627776 * (26357310083 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082E2LogUp - q11EdgeS002G039082E2LogDown) / q11EdgeS002G039082E2LogDown) = N3.frac (1) (843433922656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-844078535853388633487482198033316738232683514807288912274369801248977894469742424315332226509551241736176095206528687640 : Int) * 74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688 - (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125 : Int) * 3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727) * (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) = (-1528846159105042060286118470959730560112537288385831284734229698397569344311403128170809560033357550053511371093418170673636382960655070087945 : Int) * 3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 * 74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) = N3.frac (-1528846159105042060286118470959730560112537288385831284734229698397569344311403128170809560033357550053511371093418170673636382960655070087945) (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1528846159105042060286118470959730560112537288385831284734229698397569344311403128170809560033357550053511371093418170673636382960655070087945 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976) * (2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 : Int) = (-4540672558635763776747631066810611660311564240887755496639090812249006254605009758796596441954225361253434997387579654814026108068952383595695485094478638493 : Int) * 5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) + ((q11EdgeS002G039082E2LogK : Rat) * L2.hi)) = N3.frac (-4540672558635763776747631066810611660311564240887755496639090812249006254605009758796596441954225361253434997387579654814026108068952383595695485094478638493) (2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-844078535853388633487482198033316738232683514807288912274369801248977894469742424315332226509551241736176095206528687640 : Int) * 74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688 + (551929085246215779813473434302176828554397366124111738979363777125642146769996571931484383776453427545079415349754918038330078125 : Int) * 3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727) * (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) = (-1528846159020044981158201240868455651230002056788454090351116490594747322634054237568230087955908954951937543251475940709774125582752238056695 : Int) * 3183522280003268447616240753147973144395767584270629614788114616660938735750732858073651895669810762814696896373570249727 * 74885562835463128275087348009958991797772955867525578163795727424728155468014423779916761090886949985929531751957042968639670040478705778688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) = N3.frac (-1528846159020044981158201240868455651230002056788454090351116490594747322634054237568230087955908954951937543251475940709774125582752238056695) (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (843433922656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1528846159020044981158201240868455651230002056788454090351116490594747322634054237568230087955908954951937543251475940709774125582752238056695 : Int) * 843433922656 + (1 : Int) * 5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976) * (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) = (-1528846159013208419118850544490645429633385579936521036623486851490325307510025083272875596139179482726342422631076972670735532972084229092599 : Int) * 5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 * 843433922656 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) + ((q11EdgeS002G039082E2LogUp - q11EdgeS002G039082E2LogDown) / q11EdgeS002G039082E2LogDown)) = N3.frac (-1528846159013208419118850544490645429633385579936521036623486851490325307510025083272875596139179482726342422631076972670735532972084229092599) (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1528846159013208419118850544490645429633385579936521036623486851490325307510025083272875596139179482726342422631076972670735532972084229092599 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976) * (2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 : Int) = (-4540672558591974084260486452044611650663472371513077870578795763482468122968102855090359555054156940562289992318639593101411095958064748549443945298491642467 : Int) * 5766188338330660877181725796766842368428517601799469518612271011704067971037110631053590603998295148916573944900692308585254593116860344958976 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) + ((q11EdgeS002G039082E2LogUp - q11EdgeS002G039082E2LogDown) / q11EdgeS002G039082E2LogDown)) + ((q11EdgeS002G039082E2LogK : Rat) * L2.lo)) = N3.frac (-4540672558591974084260486452044611650663472371513077870578795763482468122968102855090359555054156940562289992318639593101411095958064748549443945298491642467) (2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1815771088652 : Int) * 2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 ≤ (-4540672558635763776747631066810611660311564240887755496639090812249006254605009758796596441954225361253434997387579654814026108068952383595695485094478638493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2097251667546068633734538979477249301569138738126137342893724771710974084649103043206358629793331027712978619534487682393744797684608292955847040501318418432 rfl
  have hInt115 : (-4540672558635763776747631066810611660311564240887755496639090812249006254605009758796596441954225361253434997387579654814026108068952383595695485094478638493 : Int) * 1099511627776 < ((-1815771088652 : Int)+1) * 2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652281193367523169425997689665875454494569377355940026134495887403895972951447909253735156445480059378740981572486112822460128385061595044152959498681581567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) + ((q11EdgeS002G039082E2LogK : Rat) * L2.hi))) = N3.frac (-1815771088652) 1099511627776 := root129_rdn_cert (-1815771088652 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1815771088633 : Int)-1) * 2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 < (-4540672558591974084260486452044611650663472371513077870578795763482468122968102855090359555054156940562289992318639593101411095958064748549443945298491642467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752936237452269512521994883506199920964952524251191692515395024112586139655792737873710357389134932664084152224185648158073550365605877187951993577021636607 rfl
  have hInt119 : (-4540672558591974084260486452044611650663472371513077870578795763482468122968102855090359555054156940562289992318639593101411095958064748549443945298491642467 : Int) * 1099511627776 ≤ (-1815771088633 : Int) * 2749532860913591803160536669143124756063708115482077369028220659114870057600550952460093786238811087091719601106973795216204926069669888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996596623461322290638541785636924835098755591230885676512825635002283917944758214586383428849676154427635448882788147058131375704064010812048006422978363392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) + ((q11EdgeS002G039082E2LogUp - q11EdgeS002G039082E2LogDown) / q11EdgeS002G039082E2LogDown)) + ((q11EdgeS002G039082E2LogK : Rat) * L2.lo))) = N3.frac (-1815771088633) 1099511627776 := root129_rup_cert (-1815771088633 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082E2LogPositive.lo = N3.frac (-453942772163) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G039082E2LogPositive.hi = N3.frac (-1815771088633) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1815771088652 : Int) * 274877906944 = (-453942772163 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) + ((q11EdgeS002G039082E2LogK : Rat) * L2.hi))) = q11EdgeS002G039082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1815771088633 : Int) * 1099511627776 = (-1815771088633 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082E2LogY * q11EdgeS002G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082E2LogY) * q11EdgeS002G039082E2LogP6) / ((1 : Rat) - (q11EdgeS002G039082E2LogY ^ 2))))) + ((q11EdgeS002G039082E2LogUp - q11EdgeS002G039082E2LogDown) / q11EdgeS002G039082E2LogDown)) + ((q11EdgeS002G039082E2LogK : Rat) * L2.lo))) = q11EdgeS002G039082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082E2LogValue : QI := ⟨((-453942772163 : Rat) / 274877906944), ((-1815771088633 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082E2LogValue_exact : logI q11EdgeS002G039082E2LogArgument = q11EdgeS002G039082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082E2LogArgument q11EdgeS002G039082E2LogK q11EdgeS002G039082E2LogPositive q11EdgeS002G039082E2LogValue q11EdgeS002G039082E2LogK_exact q11EdgeS002G039082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E2LogArgument = N3.frac (304732145957989883373691972626716113654961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (304732145957989883373691972626716113654961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304732145957989883373691972626716113654960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082E2LogPositive.lo = N3.frac (-453942772163) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G039082E2LogPositive.hi = N3.frac (-1815771088633) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G039082E2LogValue.lo = N3.frac (-453942772163) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G039082E2LogValue.hi = N3.frac (-1815771088633) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-453942772163 : Int) * 274877906944 = (-453942772163 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G039082E2LogPositive.lo = q11EdgeS002G039082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1815771088633 : Int) * 1099511627776 = (-1815771088633 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G039082E2LogPositive.hi = q11EdgeS002G039082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082E2AtanMagnitude : Rat := ((485293951412247348281 : Rat) / 263100601825000000000)
def q11EdgeS002G039082E2AtanReduced : Rat := ((263100601825000000000 : Rat) / 485293951412247348281)
def q11EdgeS002G039082E2AtanRatio : Rat := ((40907252237752651719 : Rat) / 1233688504649494696562)
def q11EdgeS002G039082E2AtanDown : Rat := ((9114537285 : Rat) / 274877906944)
def q11EdgeS002G039082E2AtanUp : Rat := ((36458149141 : Rat) / 1099511627776)
def q11EdgeS002G039082E2AtanIndex : Nat := 2
theorem q11EdgeS002G039082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082E2AtanArgument = q11EdgeS002G039082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082E2AtanArgument = N3.frac (485293951412247348281) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (485293951412247348281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485293951412247348281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082E2AtanMagnitude = N3.frac (485293951412247348281) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (485293951412247348281 : Int) * 263100601825000000000 = (485293951412247348281 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082E2AtanArgument = q11EdgeS002G039082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082E2AtanMagnitude = q11EdgeS002G039082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G039082E2AtanMagnitude = N3.frac (485293951412247348281) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (485293951412247348281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222193349587247348280 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (485293951412247348281 : Int) = (263100601825000000000 : Int) * 1 * (485293951412247348281 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082E2AtanMagnitude) = N3.frac (263100601825000000000) (485293951412247348281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082E2AtanReduced = N3.frac (263100601825000000000) (485293951412247348281) := rfl
  have hInt14 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 485293951412247348281 = (263100601825000000000 : Int) * 485293951412247348281 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082E2AtanMagnitude) = q11EdgeS002G039082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082E2AtanIndex_exact : atIdx q11EdgeS002G039082E2AtanReduced = q11EdgeS002G039082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G039082E2AtanReduced = N3.frac (263100601825000000000) (485293951412247348281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (485293951412247348281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485293951412247348280 rfl
  have hInt12 : (1 : Int) * 485293951412247348281 ≤ (263100601825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1619510863187752651719 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G039082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (485293951412247348281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485293951412247348280 rfl
  have hInt24 : (3 : Int) * 485293951412247348281 ≤ (263100601825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 648922960363257955157 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G039082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (485293951412247348281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485293951412247348280 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (263100601825000000000 : Int) * 8 < (5 : Int) * 485293951412247348281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321664942461236741404 rfl
  have hBridge37 : q11EdgeS002G039082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G039082E2AtanIndex]
theorem q11EdgeS002G039082E2AtanRatio_exact : (q11EdgeS002G039082E2AtanReduced - (q11EdgeS002G039082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082E2AtanReduced * ((q11EdgeS002G039082E2AtanIndex : Rat) / 4)) = q11EdgeS002G039082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G039082E2AtanReduced = N3.frac (263100601825000000000) (485293951412247348281) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G039082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G039082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G039082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (970587902824494696562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 2 - (1 : Int) * 485293951412247348281) * (970587902824494696562 : Int) = (40907252237752651719 : Int) * 485293951412247348281 * 2 := rfl
  have hBridge16 : (q11EdgeS002G039082E2AtanReduced - ((q11EdgeS002G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (40907252237752651719) (970587902824494696562) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (1 : Int) * (485293951412247348281 : Int) = (131550300912500000000 : Int) * 485293951412247348281 * 2 := rfl
  have hBridge22 : (q11EdgeS002G039082E2AtanReduced * ((q11EdgeS002G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (131550300912500000000) (485293951412247348281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 485293951412247348281 + (131550300912500000000 : Int) * 1) * (485293951412247348281 : Int) = (616844252324747348281 : Int) * 1 * 485293951412247348281 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082E2AtanReduced * ((q11EdgeS002G039082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (616844252324747348281) (485293951412247348281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (970587902824494696562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (485293951412247348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1233688504649494696562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (616844252324747348281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (40907252237752651719 : Int) * 485293951412247348281 * (1233688504649494696562 : Int) = (40907252237752651719 : Int) * 970587902824494696562 * (616844252324747348281 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082E2AtanReduced - ((q11EdgeS002G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082E2AtanReduced * ((q11EdgeS002G039082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (40907252237752651719) (1233688504649494696562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082E2AtanRatio = N3.frac (40907252237752651719) (1233688504649494696562) := rfl
  have hInt35 : (1233688504649494696562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1233688504649494696562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (40907252237752651719 : Int) * 1233688504649494696562 = (40907252237752651719 : Int) * 1233688504649494696562 := rfl
  have hBridge38 : ((q11EdgeS002G039082E2AtanReduced - ((q11EdgeS002G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082E2AtanReduced * ((q11EdgeS002G039082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082E2AtanDown_exact : rdn q11EdgeS002G039082E2AtanRatio = q11EdgeS002G039082E2AtanDown := by
  have hBridge1 : q11EdgeS002G039082E2AtanRatio = N3.frac (40907252237752651719) (1233688504649494696562) := rfl
  have hInt2 : 0 < (1233688504649494696562 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36458149140 : Int) * 1233688504649494696562 ≤ (40907252237752651719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 959975578721653290264 rfl
  have hInt4 : (40907252237752651719 : Int) * 1099511627776 < ((36458149140 : Int)+1) * 1233688504649494696562 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273712925927841406297 rfl
  have hBridge5 : (rdn q11EdgeS002G039082E2AtanRatio) = N3.frac (36458149140) 1099511627776 := root129_rdn_cert (36458149140 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36458149140 : Int) * 274877906944 = (9114537285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082E2AtanRatio) = q11EdgeS002G039082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082E2AtanUp_exact : rup q11EdgeS002G039082E2AtanRatio = q11EdgeS002G039082E2AtanUp := by
  have hBridge1 : q11EdgeS002G039082E2AtanRatio = N3.frac (40907252237752651719) (1233688504649494696562) := rfl
  have hInt2 : 0 < (1233688504649494696562 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36458149141 : Int)-1) * 1233688504649494696562 < (40907252237752651719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959975578721653290263 rfl
  have hInt4 : (40907252237752651719 : Int) * 1099511627776 ≤ (36458149141 : Int) * 1233688504649494696562 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273712925927841406298 rfl
  have hBridge5 : (rup q11EdgeS002G039082E2AtanRatio) = N3.frac (36458149141) 1099511627776 := root129_rup_cert (36458149141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082E2AtanUp = N3.frac (36458149141) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36458149141 : Int) * 1099511627776 = (36458149141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082E2AtanRatio) = q11EdgeS002G039082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082E2AtanH0 : Rat := ((27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111 : Rat) / (11 * 2 ^ 380))
def q11EdgeS002G039082E2AtanH1 : Rat := ((358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291 : Rat) / (33 * 2 ^ 304))
def q11EdgeS002G039082E2AtanH2 : Rat := ((4741227364875150144440408766065784800736214895851023902297435891159891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS002G039082E2AtanH3 : Rat := ((62745243963285360962766317706681002744299051031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G039082E2AtanH4 : Rat := ((830388827875780661069471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G039082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082E2AtanP1 : Rat := ((83074789919655171225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G039082E2AtanP2 : Rat := ((6901420720194840450317127010884068000625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G039082E2AtanP3 : Rat := ((573334076477341663425309119213348199358233738864327782015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G039082E2AtanP4 : Rat := ((47629607957134670241863464648653725673920878855177014346631344992229085000390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G039082E2AtanP5 : Rat := ((3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G039082E2AtanP6 : Rat := ((328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G039082E2AtanH6_exact : hsum (-q11EdgeS002G039082E2AtanDown ^ 2) 6 0 = q11EdgeS002G039082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge8 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (-83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082E2AtanH5_exact : hsum (-q11EdgeS002G039082E2AtanDown ^ 2) 5 1 = q11EdgeS002G039082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge8 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (-83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-83074789919655171225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH6)) = q11EdgeS002G039082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E2AtanDown ^ 2) 5 0 q11EdgeS002G039082E2AtanH6 q11EdgeS002G039082E2AtanH5 q11EdgeS002G039082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9325fcffe1cbdf88 : q11EdgeS002G039082E2AtanH4 = N3.frac (830388827875780661069471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanH4_exact : hsum (-q11EdgeS002G039082E2AtanDown ^ 2) 4 2 = q11EdgeS002G039082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge8 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (-83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E2AtanH4 = N3.frac (830388827875780661069471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9325fcffe1cbdf88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83074789919655171225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-83074789919655171225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH5) = N3.frac (-83074789919655171225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-83074789919655171225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830388827875780661069471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH5)) = N3.frac (830388827875780661069471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830388827875780661069471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830388827875780661069471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH5)) = q11EdgeS002G039082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E2AtanDown ^ 2) 4 1 q11EdgeS002G039082E2AtanH5 q11EdgeS002G039082E2AtanH4 q11EdgeS002G039082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d428706d10249011 : q11EdgeS002G039082E2AtanH3 = N3.frac (62745243963285360962766317706681002744299051031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanH3_exact : hsum (-q11EdgeS002G039082E2AtanDown ^ 2) 3 3 = q11EdgeS002G039082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge8 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (-83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E2AtanH3 = N3.frac (62745243963285360962766317706681002744299051031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d428706d10249011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E2AtanH4 = N3.frac (830388827875780661069471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9325fcffe1cbdf88
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83074789919655171225 : Int) * (830388827875780661069471 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-7664930825267686256894992728111893791685775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH4) = N3.frac (-7664930825267686256894992728111893791685775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-7664930825267686256894992728111893791685775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62745243963285360962766317706681002744299051031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH4)) = N3.frac (62745243963285360962766317706681002744299051031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62745243963285360962766317706681002744299051031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62745243963285360962766317706681002744299051031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH4)) = q11EdgeS002G039082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E2AtanDown ^ 2) 3 2 q11EdgeS002G039082E2AtanH4 q11EdgeS002G039082E2AtanH3 q11EdgeS002G039082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a2c5340b91e6961 : q11EdgeS002G039082E2AtanH2 = N3.frac (4741227364875150144440408766065784800736214895851023902297435891159891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanH2_exact : hsum (-q11EdgeS002G039082E2AtanDown ^ 2) 2 4 = q11EdgeS002G039082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge8 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (-83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E2AtanH2 = N3.frac (4741227364875150144440408766065784800736214895851023902297435891159891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3a2c5340b91e6961
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E2AtanH3 = N3.frac (62745243963285360962766317706681002744299051031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d428706d10249011
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83074789919655171225 : Int) * (62745243963285360962766317706681002744299051031 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-744649708672491884197177849934039564784504503223370875359902540425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH3) = N3.frac (-744649708672491884197177849934039564784504503223370875359902540425) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-744649708672491884197177849934039564784504503223370875359902540425 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4741227364875150144440408766065784800736214895851023902297435891159891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH3)) = N3.frac (4741227364875150144440408766065784800736214895851023902297435891159891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4741227364875150144440408766065784800736214895851023902297435891159891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4741227364875150144440408766065784800736214895851023902297435891159891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH3)) = q11EdgeS002G039082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E2AtanDown ^ 2) 2 3 q11EdgeS002G039082E2AtanH3 q11EdgeS002G039082E2AtanH2 q11EdgeS002G039082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_462e2b07a2eecc10 : q11EdgeS002G039082E2AtanH1 = N3.frac (358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291) (((33 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanH1_exact : hsum (-q11EdgeS002G039082E2AtanDown ^ 2) 1 5 = q11EdgeS002G039082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge8 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (-83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E2AtanH1 = N3.frac (358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_462e2b07a2eecc10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E2AtanH2 = N3.frac (4741227364875150144440408766065784800736214895851023902297435891159891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3a2c5340b91e6961
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83074789919655171225 : Int) * (4741227364875150144440408766065784800736214895851023902297435891159891 : Int) * (((11 * 2 ^ 304 : Nat) : Int) : Int) = (-78775293459664674730723647629518607601157677533309400443917006171610197090221804291467295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH2) = N3.frac (-78775293459664674730723647629518607601157677533309400443917006171610197090221804291467295) (((11 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 304 : Nat) : Int) + (-78775293459664674730723647629518607601157677533309400443917006171610197090221804291467295 : Int) * 3) * (((33 * 2 ^ 304 : Nat) : Int) : Int) = (358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291 : Int) * 3 * ((11 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH2)) = N3.frac (358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291) (((33 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291 : Int) * ((33 * 2 ^ 304 : Nat) : Int) = (358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291 : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH2)) = q11EdgeS002G039082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E2AtanDown ^ 2) 1 4 q11EdgeS002G039082E2AtanH2 q11EdgeS002G039082E2AtanH1 q11EdgeS002G039082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a81e78b81f062b1 : q11EdgeS002G039082E2AtanH0 = N3.frac (27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111) (((11 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanH0_exact : hsum (-q11EdgeS002G039082E2AtanDown ^ 2) 0 6 = q11EdgeS002G039082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge8 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (-83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082E2AtanH0 = N3.frac (27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a81e78b81f062b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082E2AtanH1 = N3.frac (358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_462e2b07a2eecc10
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83074789919655171225 : Int) * (358282005954490557159054270217162000522254964252604851910628968067856278167076594875403536291 : Int) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (-9921400792220648723798118613198473935945252827781873115229105871886716672314872594182228361685954769223368808825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH1) = N3.frac (-9921400792220648723798118613198473935945252827781873115229105871886716672314872594182228361685954769223368808825) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 380 : Nat) : Int) + (-9921400792220648723798118613198473935945252827781873115229105871886716672314872594182228361685954769223368808825 : Int) * 1) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111 : Int) * 1 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH1)) = N3.frac (27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111 : Int) * ((11 * 2 ^ 380 : Nat) : Int) = (27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111 : Int) * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082E2AtanDown ^ 2)) * q11EdgeS002G039082E2AtanH1)) = q11EdgeS002G039082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082E2AtanDown ^ 2) 0 5 q11EdgeS002G039082E2AtanH1 q11EdgeS002G039082E2AtanH0 q11EdgeS002G039082E2AtanH1_exact hBridge33
theorem q11EdgeS002G039082E2AtanP0_exact : (q11EdgeS002G039082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1e94d49687a06f4 : q11EdgeS002G039082E2AtanP1 = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanP1_exact : (q11EdgeS002G039082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G039082E2AtanP1 = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c1e94d49687a06f4
  have hBridge2 : q11EdgeS002G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge10 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (83074789919655171225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E2AtanP0 * (q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83074789919655171225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (83074789919655171225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E2AtanP0 * (q11EdgeS002G039082E2AtanDown ^ 2)) = q11EdgeS002G039082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2AtanDown ^ 2) 0 q11EdgeS002G039082E2AtanP0 q11EdgeS002G039082E2AtanP1 q11EdgeS002G039082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_66e15e60ebcc46c2 : q11EdgeS002G039082E2AtanP2 = N3.frac (6901420720194840450317127010884068000625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanP2_exact : (q11EdgeS002G039082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G039082E2AtanP2 = N3.frac (6901420720194840450317127010884068000625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_66e15e60ebcc46c2
  have hBridge2 : q11EdgeS002G039082E2AtanP1 = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c1e94d49687a06f4
  have hBridge3 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge10 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83074789919655171225 : Int) * (83074789919655171225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6901420720194840450317127010884068000625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E2AtanP1 * (q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (6901420720194840450317127010884068000625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6901420720194840450317127010884068000625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6901420720194840450317127010884068000625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E2AtanP1 * (q11EdgeS002G039082E2AtanDown ^ 2)) = q11EdgeS002G039082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2AtanDown ^ 2) 1 q11EdgeS002G039082E2AtanP1 q11EdgeS002G039082E2AtanP2 q11EdgeS002G039082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_edd3189b4c07e1a7 : q11EdgeS002G039082E2AtanP3 = N3.frac (573334076477341663425309119213348199358233738864327782015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanP3_exact : (q11EdgeS002G039082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G039082E2AtanP3 = N3.frac (573334076477341663425309119213348199358233738864327782015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_edd3189b4c07e1a7
  have hBridge2 : q11EdgeS002G039082E2AtanP2 = N3.frac (6901420720194840450317127010884068000625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_66e15e60ebcc46c2
  have hBridge3 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge10 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6901420720194840450317127010884068000625 : Int) * (83074789919655171225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (573334076477341663425309119213348199358233738864327782015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E2AtanP2 * (q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (573334076477341663425309119213348199358233738864327782015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (573334076477341663425309119213348199358233738864327782015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (573334076477341663425309119213348199358233738864327782015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E2AtanP2 * (q11EdgeS002G039082E2AtanDown ^ 2)) = q11EdgeS002G039082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2AtanDown ^ 2) 2 q11EdgeS002G039082E2AtanP2 q11EdgeS002G039082E2AtanP3 q11EdgeS002G039082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87098ec7d4f5da38 : q11EdgeS002G039082E2AtanP4 = N3.frac (47629607957134670241863464648653725673920878855177014346631344992229085000390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanP4_exact : (q11EdgeS002G039082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G039082E2AtanP4 = N3.frac (47629607957134670241863464648653725673920878855177014346631344992229085000390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_87098ec7d4f5da38
  have hBridge2 : q11EdgeS002G039082E2AtanP3 = N3.frac (573334076477341663425309119213348199358233738864327782015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_edd3189b4c07e1a7
  have hBridge3 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge10 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (573334076477341663425309119213348199358233738864327782015625 : Int) * (83074789919655171225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (47629607957134670241863464648653725673920878855177014346631344992229085000390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E2AtanP3 * (q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (47629607957134670241863464648653725673920878855177014346631344992229085000390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47629607957134670241863464648653725673920878855177014346631344992229085000390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (47629607957134670241863464648653725673920878855177014346631344992229085000390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E2AtanP3 * (q11EdgeS002G039082E2AtanDown ^ 2)) = q11EdgeS002G039082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2AtanDown ^ 2) 3 q11EdgeS002G039082E2AtanP3 q11EdgeS002G039082E2AtanP4 q11EdgeS002G039082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8544cf4c39354717 : q11EdgeS002G039082E2AtanP5 = N3.frac (3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanP5_exact : (q11EdgeS002G039082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G039082E2AtanP5 = N3.frac (3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8544cf4c39354717
  have hBridge2 : q11EdgeS002G039082E2AtanP4 = N3.frac (47629607957134670241863464648653725673920878855177014346631344992229085000390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_87098ec7d4f5da38
  have hBridge3 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge10 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47629607957134670241863464648653725673920878855177014346631344992229085000390625 : Int) * (83074789919655171225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E2AtanP4 * (q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E2AtanP4 * (q11EdgeS002G039082E2AtanDown ^ 2)) = q11EdgeS002G039082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2AtanDown ^ 2) 4 q11EdgeS002G039082E2AtanP4 q11EdgeS002G039082E2AtanP5 q11EdgeS002G039082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0b13237fe1b9ea1 : q11EdgeS002G039082E2AtanP6 = N3.frac (328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanP6_exact : (q11EdgeS002G039082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G039082E2AtanP6 = N3.frac (328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e0b13237fe1b9ea1
  have hBridge2 : q11EdgeS002G039082E2AtanP5 = N3.frac (3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8544cf4c39354717
  have hBridge3 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9114537285 : Int) * (9114537285 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (83074789919655171225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082E2AtanDown ^ 2) = (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanDown) := pow_two q11EdgeS002G039082E2AtanDown
  have hBridge10 : (q11EdgeS002G039082E2AtanDown ^ 2) = N3.frac (83074789919655171225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3956819674994499036125693914160724138954236363972276385156670952651168956851001549912444426259765625 : Int) * (83074789919655171225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082E2AtanP5 * (q11EdgeS002G039082E2AtanDown ^ 2)) = N3.frac (328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082E2AtanP5 * (q11EdgeS002G039082E2AtanDown ^ 2)) = q11EdgeS002G039082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082E2AtanDown ^ 2) 5 q11EdgeS002G039082E2AtanP5 q11EdgeS002G039082E2AtanP6 q11EdgeS002G039082E2AtanP5_exact hBridge19
def q11EdgeS002G039082E2AtanSeries : QI := ⟨((242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305 : Rat) / (143 * 2 ^ 494)), ((242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767 : Rat) / (143 * 2 ^ 494))⟩
def q11EdgeS002G039082E2AtanShifted : QI := ⟨((1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109 : Rat) / (68187713623046875 * 2 ^ 494)), ((346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS002G039082E2AtanPositive : QI := ⟨((749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393 : Rat) / (13637542724609375 * 2 ^ 494)), ((3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS002G039082E2AtanValue : QI := ⟨((147609761585 : Rat) / 137438953472), ((590439046341 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c467ea7fc7e7bad6 : q11EdgeS002G039082E2AtanSeries.lo = N3.frac (242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80e0a94ae3f42dec : q11EdgeS002G039082E2AtanSeries.hi = N3.frac (242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanSeries_exact : atser q11EdgeS002G039082E2AtanRatio = q11EdgeS002G039082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082E2AtanRatio q11EdgeS002G039082E2AtanDown q11EdgeS002G039082E2AtanUp q11EdgeS002G039082E2AtanH0 q11EdgeS002G039082E2AtanP6 q11EdgeS002G039082E2AtanSeries
    q11EdgeS002G039082E2AtanDown_exact q11EdgeS002G039082E2AtanUp_exact q11EdgeS002G039082E2AtanH0_exact q11EdgeS002G039082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E2AtanDown = N3.frac (9114537285) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G039082E2AtanUp = N3.frac (36458149141) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082E2AtanH0 = N3.frac (27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a81e78b81f062b1
  have hBridge7 : q11EdgeS002G039082E2AtanP6 = N3.frac (328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e0b13237fe1b9ea1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9114537285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9114537285 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (9114537285 : Int) * (27078957859228983809718041950235536017056375495617212711099222609547047001232017422753125821871693548285333374527111 : Int) * (((11 * 2 ^ 418 : Nat) : Int) : Int) = (246812171046886354286336438692615907559420730401763439343089797809231556854376663735452972653745819331940618860782222452833635 : Int) * 274877906944 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanH0) = N3.frac (246812171046886354286336438692615907559420730401763439343089797809231556854376663735452972653745819331940618860782222452833635) (((11 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9114537285 : Int) * (328711963250126259300360261398758767180251076773072998294618431478207125105141712906861756383225551076549767187744140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2996057445068825571350711616451333036185032754909571326983041108556336506723473687498357210895496033851884742190763564766845703125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanP6) = N3.frac (2996057445068825571350711616451333036185032754909571326983041108556336506723473687498357210895496033851884742190763564766845703125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2996057445068825571350711616451333036185032754909571326983041108556336506723473687498357210895496033851884742190763564766845703125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2996057445068825571350711616451333036185032754909571326983041108556336506723473687498357210895496033851884742190763564766845703125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanP6) / (13 : Rat)) = N3.frac (2996057445068825571350711616451333036185032754909571326983041108556336506723473687498357210895496033851884742190763564766845703125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((246812171046886354286336438692615907559420730401763439343089797809231556854376663735452972653745819331940618860782222452833635 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2996057445068825571350711616451333036185032754909571326983041108556336506723473687498357210895496033851884742190763564766845703125 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanH0) - ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanP6) / (13 : Rat))) = N3.frac (242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((246812171046886354286336438692615907559420730401763439343089797809231556854376663735452972653745819331940618860782222452833635 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2996057445068825571350711616451333036185032754909571326983041108556336506723473687498357210895496033851884742190763564766845703125 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (242431805016150046613942238479090214841007200210342219769488116867717830828056015113847215264314530221408650780230172976912472339204751456820087446055 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanH0) + ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanP6) / (13 : Rat))) = N3.frac (242431805016150046613942238479090214841007200210342219769488116867717830828056015113847215264314530221408650780230172976912472339204751456820087446055) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36458149141 : Int) * 274877906944 - (9114537285 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G039082E2AtanUp - q11EdgeS002G039082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((242431805016150046613942238479090214841007200210342219769488116867717830828056015113847215264314530221408650780230172976912472339204751456820087446055 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 494 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767 : Int) * ((143 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanH0) + ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G039082E2AtanUp - q11EdgeS002G039082E2AtanDown)) = N3.frac (242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082E2AtanSeries.lo = N3.frac (242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c467ea7fc7e7bad6
  have hBridge52 : q11EdgeS002G039082E2AtanSeries.hi = N3.frac (242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80e0a94ae3f42dec
  have hInt53 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanH0) - ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanP6) / (13 : Rat))) = q11EdgeS002G039082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanH0) + ((q11EdgeS002G039082E2AtanDown * q11EdgeS002G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G039082E2AtanUp - q11EdgeS002G039082E2AtanDown)) = q11EdgeS002G039082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_029e0e96d8888d36 : q11EdgeS002G039082E2AtanShifted.lo = N3.frac (1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1764cd49ed964bd1 : q11EdgeS002G039082E2AtanShifted.hi = N3.frac (346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanShifted_exact : atanS q11EdgeS002G039082E2AtanReduced = q11EdgeS002G039082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082E2AtanReduced q11EdgeS002G039082E2AtanRatio q11EdgeS002G039082E2AtanIndex q11EdgeS002G039082E2AtanSeries q11EdgeS002G039082E2AtanShifted
    q11EdgeS002G039082E2AtanIndex_exact q11EdgeS002G039082E2AtanRatio_exact q11EdgeS002G039082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G039082E2AtanSeries.lo = N3.frac (242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c467ea7fc7e7bad6
  have hBridge9 : q11EdgeS002G039082E2AtanSeries.hi = N3.frac (242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80e0a94ae3f42dec
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt12 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (242431805016150046548028974687576052271291544648412892973417396259707261634429110725607812116398109096444792140529260232171008011007953031949481977305 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109 : Int) * 1000000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G039082E2AtanSeries.lo) = N3.frac (1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt17 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (242431805022802074618695632741397626330798217708746745502498451755414029130957225878661033058595830717541014932242271574653020399652460130925168777767 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983 : Int) * 1000000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G039082E2AtanSeries.hi) = N3.frac (346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G039082E2AtanShifted.lo = N3.frac (1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_029e0e96d8888d36
  have hBridge21 : q11EdgeS002G039082E2AtanShifted.hi = N3.frac (346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1764cd49ed964bd1
  have hInt22 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G039082E2AtanSeries.lo) = q11EdgeS002G039082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G039082E2AtanSeries.hi) = q11EdgeS002G039082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G039082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c357362d4172b79 : q11EdgeS002G039082E2AtanPositive.lo = N3.frac (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_897072995d71f007 : q11EdgeS002G039082E2AtanPositive.hi = N3.frac (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082E2AtanPositive_exact : atanP q11EdgeS002G039082E2AtanMagnitude = q11EdgeS002G039082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082E2AtanMagnitude q11EdgeS002G039082E2AtanReduced q11EdgeS002G039082E2AtanShifted q11EdgeS002G039082E2AtanPositive
    q11EdgeS002G039082E2AtanReduced_exact q11EdgeS002G039082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E2AtanMagnitude = N3.frac (485293951412247348281) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (485293951412247348281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222193349587247348280 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082E2AtanShifted.lo = N3.frac (1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_029e0e96d8888d36
  have hBridge24 : q11EdgeS002G039082E2AtanShifted.hi = N3.frac (346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1764cd49ed964bd1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) - (346521581295480366788642127567412668572359543766883523974317305481650585340744965864382848324120802296901497190056645501155120348711399372887839262407048544816388983 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082E2AtanShifted.hi) = N3.frac (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (1732607906474229899778218953784910939959996898584296017152844578771561718634147686461671865343853725225016743550946554034507889711481103399093381317196188294501480109 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082E2AtanShifted.lo) = N3.frac (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082E2AtanPositive.lo = N3.frac (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c357362d4172b79
  have hBridge46 : q11EdgeS002G039082E2AtanPositive.hi = N3.frac (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_897072995d71f007
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082E2AtanShifted.hi) = q11EdgeS002G039082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082E2AtanShifted.lo) = q11EdgeS002G039082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082E2AtanValue_exact : atanI q11EdgeS002G039082E2AtanArgument = q11EdgeS002G039082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082E2AtanArgument q11EdgeS002G039082E2AtanMagnitude q11EdgeS002G039082E2AtanPositive q11EdgeS002G039082E2AtanValue
    q11EdgeS002G039082E2AtanMagnitude_exact q11EdgeS002G039082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E2AtanArgument = N3.frac (485293951412247348281) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (485293951412247348281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485293951412247348281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082E2AtanPositive.lo = N3.frac (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c357362d4172b79
  have hBridge10 : q11EdgeS002G039082E2AtanPositive.hi = N3.frac (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_897072995d71f007
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1180878092680 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 653468890113390019336369909600980311891676065844282576622621254280798042432000246939645969321051420939154942641145366617953069077667523662038818233895696835404627968 rfl
  have hInt13 : (749133505126320472259554679598783309530316568446512676983803249046539310029181254626843190329573047378653430473039387625917627174152303524489769618637667767174112393 : Int) * 1099511627776 < ((1180878092680 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44046801597839494862955721430930284549026331657421914897471628885495955460541133805984925582197566366868887281293925685248587988173452586085392966104303164595372031 rfl
  have hBridge14 : (rdn q11EdgeS002G039082E2AtanPositive.lo) = N3.frac (1180878092680) 1099511627776 := root129_rdn_cert (1180878092680 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1180878092682 : Int)-1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) < (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3267344508132281751188723436225010079632415171234330597382298608965884097487808507919241057562324918841693136236834351439418461231939281215494405197558625871463448575 rfl
  have hInt17 : (3745667525634774295480202974338849688408366803258482752548775753806930370503485738073615677871929057671398667137114836283506443650898393395374704514673417671654132051 : Int) * 1099511627776 ≤ (1180878092682 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 220233950423865819807904718934542902571096816274191860218165806865585891974898395808913416953920017688426013375362110076589824097265600025126650802441374128536551424 rfl
  have hBridge18 : (rup q11EdgeS002G039082E2AtanPositive.hi) = N3.frac (1180878092682) 1099511627776 := root129_rup_cert (1180878092682 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082E2AtanValue.lo = N3.frac (147609761585) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G039082E2AtanValue.hi = N3.frac (590439046341) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1180878092680 : Int) * 137438953472 = (147609761585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082E2AtanPositive.lo) = q11EdgeS002G039082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1180878092682 : Int) * 549755813888 = (590439046341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082E2AtanPositive.hi) = q11EdgeS002G039082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082E2 : EV := ⟨⟨((-131585958693 : Rat) / 274877906944), ((-526343834767 : Rat) / 1099511627776)⟩, ⟨((-453942772163 : Rat) / 549755813888), ((-1815771088633 : Rat) / 2199023255552)⟩, ⟨((147609761585 : Rat) / 137438953472), ((590439046341 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G039082E2AtU_exact : edge q11EdgeS002G039082E2U q11EdgeS002G039082Y = q11EdgeS002G039082E2 := by
  refine q11Edge082_exact q11EdgeS002G039082E2U q11EdgeS002G039082Y q11EdgeS002G039082E2LogArgument q11EdgeS002G039082E2AtanArgument q11EdgeS002G039082E2LogValue q11EdgeS002G039082E2AtanValue q11EdgeS002G039082E2
    q11EdgeS002G039082E2LogArgument_exact q11EdgeS002G039082E2AtanArgument_exact q11EdgeS002G039082E2LogValue_exact q11EdgeS002G039082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082E2U = N3.frac (485293951412247348281) (1260559970508674845000) := rfl
  have hBridge5 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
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
  have hInt17 : 0 < (1260559970508674845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260559970508674844999 rfl
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (485293951412247348281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485293951412247348281 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082E2LogValue.lo = N3.frac (-453942772163) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G039082E2LogValue.hi = N3.frac (-1815771088633) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-453942772163 : Int) * (549755813888 : Int) = (-453942772163 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.lo) = N3.frac (-453942772163) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1815771088633 : Int) * (2199023255552 : Int) = (-1815771088633 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.hi) = N3.frac (-1815771088633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082E2AtanValue.lo = N3.frac (147609761585) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G039082E2AtanValue.hi = N3.frac (590439046341) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-453942772163 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1003698586051 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1003698586051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (485293951412247348281 : Int) * (-1003698586051 : Int) * (693000172541629816777327247360000 : Int) = (-487088852851575358073913845428331 : Int) * 1260559970508674845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.lo) - (1 : Rat))) = N3.frac (-487088852851575358073913845428331) (693000172541629816777327247360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541406384798148294357286912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (147609761585 : Int) * (541406384798148294357286912 : Int) = (121363178463307080914453125 : Int) * 252111994101734969 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082E2AtanValue.lo) = N3.frac (121363178463307080914453125) (541406384798148294357286912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693000172541629816777327247360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541406384798148294357286912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23896557673849304026804387840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-487088852851575358073913845428331 : Int) * 541406384798148294357286912 + (121363178463307080914453125 : Int) * 693000172541629816777327247360000) * (23896557673849304026804387840000 : Int) = (-11439447738570423948393580876839 : Int) * 693000172541629816777327247360000 * 541406384798148294357286912 := rfl
  have hBridge57 : ((q11EdgeS002G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E2AtanValue.lo)) = N3.frac (-11439447738570423948393580876839) (23896557673849304026804387840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1815771088633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4014794344185 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4014794344185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (554400138033303853421861797888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (485293951412247348281 : Int) * (-4014794344185 : Int) * (554400138033303853421861797888000 : Int) = (-389671082279416169443764536419197 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.hi) - (1 : Rat))) = N3.frac (-389671082279416169443764536419197) (554400138033303853421861797888000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (590439046341 : Int) * (2165625539192593177429147648 : Int) = (485452713854050513038515625 : Int) * 252111994101734969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082E2AtanValue.hi) = N3.frac (485452713854050513038515625) (2165625539192593177429147648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (554400138033303853421861797888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165625539192593177429147648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (554400138033303853421861797888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-389671082279416169443764536419197 : Int) * 2165625539192593177429147648 + (485452713854050513038515625 : Int) * 554400138033303853421861797888000) * (554400138033303853421861797888000 : Int) = (-265395187532779238105904536419197 : Int) * 554400138033303853421861797888000 * 2165625539192593177429147648 := rfl
  have hBridge77 : ((q11EdgeS002G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E2AtanValue.hi)) = N3.frac (-265395187532779238105904536419197) (554400138033303853421861797888000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23896557673849304026804387840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-526343834772 : Int) * 23896557673849304026804387840000 ≤ (-11439447738570423948393580876839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10057809202883842218811704999936 rfl
  have hInt80 : (-11439447738570423948393580876839 : Int) * 1099511627776 < ((-526343834772 : Int)+1) * 23896557673849304026804387840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13838748470965461807992682840063 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E2AtanValue.lo))) = N3.frac (-526343834772) 1099511627776 := root129_rdn_cert (-526343834772 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (554400138033303853421861797888000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-526343834767 : Int)-1) * 554400138033303853421861797888000 < (-265395187532779238105904536419197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274794459533933631358915605168127 rfl
  have hInt84 : (-265395187532779238105904536419197 : Int) * 1099511627776 ≤ (-526343834767 : Int) * 554400138033303853421861797888000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279605678499370222062946192719872 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E2AtanValue.hi))) = N3.frac (-526343834767) 1099511627776 := root129_rup_cert (-526343834767 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082E2.g.lo = N3.frac (-131585958693) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-526343834772 : Int) * 274877906944 = (-131585958693 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E2AtanValue.lo))) = q11EdgeS002G039082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082E2.g.hi = N3.frac (-526343834767) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-526343834767 : Int) * 1099511627776 = (-526343834767 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082E2AtanValue.hi))) = q11EdgeS002G039082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082E2.l.lo = N3.frac (-453942772163) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-453942772163 : Int) * 549755813888 = (-453942772163 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.lo) = q11EdgeS002G039082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082E2.l.hi = N3.frac (-1815771088633) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1815771088633 : Int) * 2199023255552 = (-1815771088633 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082E2LogValue.hi) = q11EdgeS002G039082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082E2.a.lo = N3.frac (147609761585) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (147609761585 : Int) * 137438953472 = (147609761585 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G039082E2AtanValue.lo = q11EdgeS002G039082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082E2.a.hi = N3.frac (590439046341) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (590439046341 : Int) * 549755813888 = (590439046341 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G039082E2AtanValue.hi = q11EdgeS002G039082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082E2_exact : edge (q11EdgeS002G039082X - 2) q11EdgeS002G039082Y = q11EdgeS002G039082E2 := by
  rw [q11EdgeS002G039082E2U_exact]
  exact q11EdgeS002G039082E2AtU_exact

end Li2Lean.P0.Q11Data
end
