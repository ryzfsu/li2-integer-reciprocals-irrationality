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
def q11EdgeS002G039082P01U : Rat := ((1266851951744421985703 : Rat) / 630279985254337422500)
def q11EdgeS002G039082P01LogArgument : Rat := ((1622219349308820589797099655903997536404209 : Rat) / 397252859812207798741164849483943506250000)
def q11EdgeS002G039082P01AtanArgument : Rat := ((1266851951744421985703 : Rat) / 131550300912500000000)
theorem q11EdgeS002G039082P01U_exact : q11EdgeS002G039082X - pinnedEdge 1 = q11EdgeS002G039082P01U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (12 : Int) * 1260559970508674845000) * (630279985254337422500 : Int) = (1266851951744421985703 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 1) = N3.frac (1266851951744421985703) (630279985254337422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P01U = N3.frac (1266851951744421985703) (630279985254337422500) := rfl
  have hInt9 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1266851951744421985703 : Int) * 630279985254337422500 = (1266851951744421985703 : Int) * 630279985254337422500 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 1) = q11EdgeS002G039082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P01LogArgument_exact : q11EdgeS002G039082P01U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P01LogArgument := by
  have hBridge1 : q11EdgeS002G039082P01U = N3.frac (1266851951744421985703) (630279985254337422500) := rfl
  have hInt2 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266851951744421985703 : Int) * (1266851951744421985703 : Int) * (397252859812207798741164849483943506250000 : Int) = (1604913867638651291464443405903997536404209 : Int) * 630279985254337422500 * 630279985254337422500 := rfl
  have hBridge6 : (q11EdgeS002G039082P01U * q11EdgeS002G039082P01U) = N3.frac (1604913867638651291464443405903997536404209) (397252859812207798741164849483943506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01U ^ 2) = (q11EdgeS002G039082P01U * q11EdgeS002G039082P01U) := pow_two q11EdgeS002G039082P01U
  have hBridge8 : (q11EdgeS002G039082P01U ^ 2) = N3.frac (1604913867638651291464443405903997536404209) (397252859812207798741164849483943506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt10 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52620120365000000 : Int) * (52620120365000000 : Int) * (63560457569953247798586375917430961 : Int) = (2768877067227087733225000000000000 : Int) * 252111994101734969 * 252111994101734969 := rfl
  have hBridge14 : (q11EdgeS002G039082Y * q11EdgeS002G039082Y) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G039082Y ^ 2) = (q11EdgeS002G039082Y * q11EdgeS002G039082Y) := pow_two q11EdgeS002G039082Y
  have hBridge16 : (q11EdgeS002G039082Y ^ 2) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := hBridge15.trans hBridge14
  have hInt17 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1604913867638651291464443405903997536404209 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 397252859812207798741164849483943506250000) * (397252859812207798741164849483943506250000 : Int) = (1622219349308820589797099655903997536404209 : Int) * 397252859812207798741164849483943506250000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P01U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (1622219349308820589797099655903997536404209) (397252859812207798741164849483943506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P01LogArgument = N3.frac (1622219349308820589797099655903997536404209) (397252859812207798741164849483943506250000) := rfl
  have hInt23 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1622219349308820589797099655903997536404209 : Int) * 397252859812207798741164849483943506250000 = (1622219349308820589797099655903997536404209 : Int) * 397252859812207798741164849483943506250000 := rfl
  have hBridge26 : ((q11EdgeS002G039082P01U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P01AtanArgument_exact : q11EdgeS002G039082P01U / q11EdgeS002G039082Y = q11EdgeS002G039082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P01U = N3.frac (1266851951744421985703) (630279985254337422500) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1266851951744421985703 : Int) * 252111994101734969 * (131550300912500000000 : Int) = (1266851951744421985703 : Int) * 630279985254337422500 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P01U / q11EdgeS002G039082Y) = N3.frac (1266851951744421985703) (131550300912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P01AtanArgument = N3.frac (1266851951744421985703) (131550300912500000000) := rfl
  have hInt10 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266851951744421985703 : Int) * 131550300912500000000 = (1266851951744421985703 : Int) * 131550300912500000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P01U / q11EdgeS002G039082Y) = q11EdgeS002G039082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P01LogK : Int := 2
def q11EdgeS002G039082P01LogDown : Rat := ((1122489740043 : Rat) / 1099511627776)
def q11EdgeS002G039082P01LogUp : Rat := ((280622435011 : Rat) / 274877906944)
def q11EdgeS002G039082P01LogY : Rat := ((22978112267 : Rat) / 2222001367819)
theorem q11EdgeS002G039082P01LogK_exact : logRed q11EdgeS002G039082P01LogArgument = q11EdgeS002G039082P01LogK := by
  have hBridge1 : q11EdgeS002G039082P01LogArgument = N3.frac (1622219349308820589797099655903997536404209) (397252859812207798741164849483943506250000) := rfl
  have hInt2 : (397252859812207798741164849483943506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37395161425425434740301424322363413750689 : Int) * 1622219349308820589797099655903997536404209 + (-152706652542486604192687368128092010143929 : Int) * 397252859812207798741164849483943506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P01LogArgument.num = (1622219349308820589797099655903997536404209 : Int) ∧ q11EdgeS002G039082P01LogArgument.den = (397252859812207798741164849483943506250000 : Nat) := N3.canonical hInt2 (37395161425425434740301424322363413750689) (-152706652542486604192687368128092010143929) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1622219349308820589797099655903997536404209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1622219349308820589797099655903997536404209 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1622219349308820589797099655903997536404209 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397252859812207798741164849483943506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397252859812207798741164849483943506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397252859812207798741164849483943506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1622219349308820589797099655903997536404209 : Int) * 1 * (1589011439248831194964659397935774025000000 : Int) = (1622219349308820589797099655903997536404209 : Int) * 397252859812207798741164849483943506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P01LogArgument / pow2z (2 : Int)) = N3.frac (1622219349308820589797099655903997536404209) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1622219349308820589797099655903997536404209 : Int) * 3 ≤ (4 : Int) * 1589011439248831194964659397935774025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1489387709068863010467338624031103490787373 rfl
  have hBridge42 : (q11EdgeS002G039082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt45 : (2 : Int) * 1589011439248831194964659397935774025000000 ≤ (1622219349308820589797099655903997536404209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1688635169428799379461980171840444559212627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1622219349308820589797099655903997536404209 : Int) - (Nat.log2 397252859812207798741164849483943506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G039082P01LogDown_exact : rdn (q11EdgeS002G039082P01LogArgument / pow2z q11EdgeS002G039082P01LogK) = q11EdgeS002G039082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogArgument = N3.frac (1622219349308820589797099655903997536404209) (397252859812207798741164849483943506250000) := rfl
  have hInt10 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1622219349308820589797099655903997536404209 : Int) * 1 * (1589011439248831194964659397935774025000000 : Int) = (1622219349308820589797099655903997536404209 : Int) * 397252859812207798741164849483943506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P01LogArgument / pow2z q11EdgeS002G039082P01LogK) = N3.frac (1622219349308820589797099655903997536404209) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1589011439248831194964659397935774025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1122489740043 : Int) * 1589011439248831194964659397935774025000000 ≤ (1622219349308820589797099655903997536404209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491051975083842065729943905043872412709184 rfl
  have hInt18 : (1622219349308820589797099655903997536404209 : Int) * 1099511627776 < ((1122489740043 : Int)+1) * 1589011439248831194964659397935774025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097959464164989129234715492891901612290815 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P01LogArgument / pow2z q11EdgeS002G039082P01LogK)) = N3.frac (1122489740043) 1099511627776 := root129_rdn_cert (1122489740043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P01LogDown = N3.frac (1122489740043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122489740043 : Int) * 1099511627776 = (1122489740043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P01LogArgument / pow2z q11EdgeS002G039082P01LogK)) = q11EdgeS002G039082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P01LogUp_exact : rup (q11EdgeS002G039082P01LogArgument / pow2z q11EdgeS002G039082P01LogK) = q11EdgeS002G039082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogArgument = N3.frac (1622219349308820589797099655903997536404209) (397252859812207798741164849483943506250000) := rfl
  have hInt10 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1622219349308820589797099655903997536404209 : Int) * 1 * (1589011439248831194964659397935774025000000 : Int) = (1622219349308820589797099655903997536404209 : Int) * 397252859812207798741164849483943506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P01LogArgument / pow2z q11EdgeS002G039082P01LogK) = N3.frac (1622219349308820589797099655903997536404209) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1589011439248831194964659397935774025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1122489740044 : Int)-1) * 1589011439248831194964659397935774025000000 < (1622219349308820589797099655903997536404209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491051975083842065729943905043872412709183 rfl
  have hInt18 : (1622219349308820589797099655903997536404209 : Int) * 1099511627776 ≤ (1122489740044 : Int) * 1589011439248831194964659397935774025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097959464164989129234715492891901612290816 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P01LogArgument / pow2z q11EdgeS002G039082P01LogK)) = N3.frac (1122489740044) 1099511627776 := root129_rup_cert (1122489740044 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P01LogUp = N3.frac (280622435011) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122489740044 : Int) * 274877906944 = (280622435011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P01LogArgument / pow2z q11EdgeS002G039082P01LogK)) = q11EdgeS002G039082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P01LogY_exact : logCoordinate q11EdgeS002G039082P01LogDown = q11EdgeS002G039082P01LogY := by
  have hBridge1 : q11EdgeS002G039082P01LogDown = N3.frac (1122489740043) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1122489740043 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (22978112267 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P01LogDown - (1 : Rat)) = N3.frac (22978112267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1122489740043 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2222001367819 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P01LogDown + (1 : Rat)) = N3.frac (2222001367819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22978112267 : Int) * 1099511627776 * (2222001367819 : Int) = (22978112267 : Int) * 1099511627776 * (2222001367819 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P01LogDown - (1 : Rat)) / (q11EdgeS002G039082P01LogDown + (1 : Rat))) = N3.frac (22978112267) (2222001367819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P01LogDown = ((q11EdgeS002G039082P01LogDown - (1 : Rat)) / (q11EdgeS002G039082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P01LogDown = N3.frac (22978112267) (2222001367819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt23 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22978112267 : Int) * 2222001367819 = (22978112267 : Int) * 2222001367819 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P01LogDown = q11EdgeS002G039082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P01LogH0 : Rat := ((924207003326633188274068010001329125324521403413088725683164914916913193468816398791691422636977095469002740295906711659718948 : Rat) / 924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315)
def q11EdgeS002G039082P01LogH1 : Rat := ((62398154048265740135383090295780601056778468938626833344746606114447072322975687136354451299931275497 : Rat) / 187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915)
def q11EdgeS002G039082P01LogH2 : Rat := ((7582975564598891568833810888022422691598993187147809029578186505977469232928 : Rat) / 37911981649169039222213155309183493154824698384775555300169466785405889510515)
def q11EdgeS002G039082P01LogH3 : Rat := ((219409749482317230586123446429331207660245684899485 : Rat) / 1535740499168717908844358702444814200404573415460623)
def q11EdgeS002G039082P01LogH4 : Rat := ((4937722073388615447263452 : Rat) / 44435610707305562359350849)
def q11EdgeS002G039082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P01LogP1 : Rat := ((527993643354855879289 : Rat) / 4937290078589506928816761)
def q11EdgeS002G039082P01LogP2 : Rat := ((278777287423134746017457414719969339145521 : Rat) / 24376833320138379505466011149917685720707514531121)
def q11EdgeS002G039082P01LogP3 : Rat := ((147192635671124756483975843294110978068313591472607102381014569 : Rat) / 120355497298949330864168747013280930650237137729446207302125291382240919081)
def q11EdgeS002G039082P01LogP4 : Rat := ((77716775983001082239404678714592027667349021386014772905227381995026237382414361441 : Rat) / 594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641)
def q11EdgeS002G039082P01LogP5 : Rat := ((41033963701057902361479960820864550416007498206893401777636636889734626658448265323714209537887512095449 : Rat) / 2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801)
def q11EdgeS002G039082P01LogP6 : Rat := ((21665671995812468091627918067290425404146124748615626434261292770574779272486611416052238856537948084393344694910177790255761 : Rat) / 14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561)
theorem q11EdgeS002G039082P01LogH6_exact : hsum (q11EdgeS002G039082P01LogY ^ 2) 6 0 = q11EdgeS002G039082P01LogH6 := by
  have hBridge1 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt2 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge6 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge8 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P01LogH5_exact : hsum (q11EdgeS002G039082P01LogY ^ 2) 5 1 = q11EdgeS002G039082P01LogH5 := by
  have hBridge1 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt2 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge6 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge8 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (527993643354855879289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4937290078589506928816761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH6)) = q11EdgeS002G039082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 5 0 q11EdgeS002G039082P01LogH6 q11EdgeS002G039082P01LogH5 q11EdgeS002G039082P01LogH6_exact hBridge32
theorem q11EdgeS002G039082P01LogH4_exact : hsum (q11EdgeS002G039082P01LogY ^ 2) 4 2 = q11EdgeS002G039082P01LogH4 := by
  have hBridge1 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt2 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge6 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge8 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogH4 = N3.frac (4937722073388615447263452) (44435610707305562359350849) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (527993643354855879289 : Int) * (1 : Int) * (4937290078589506928816761 : Int) = (47999422123168716299 : Int) * 4937290078589506928816761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH5) = N3.frac (47999422123168716299) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44435610707305562359350849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4937290078589506928816761 + (47999422123168716299 : Int) * 9) * (44435610707305562359350849 : Int) = (4937722073388615447263452 : Int) * 9 * 4937290078589506928816761 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH5)) = N3.frac (4937722073388615447263452) (44435610707305562359350849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44435610707305562359350849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44435610707305562359350849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4937722073388615447263452 : Int) * 44435610707305562359350849 = (4937722073388615447263452 : Int) * 44435610707305562359350849 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH5)) = q11EdgeS002G039082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 4 1 q11EdgeS002G039082P01LogH5 q11EdgeS002G039082P01LogH4 q11EdgeS002G039082P01LogH5_exact hBridge32
theorem q11EdgeS002G039082P01LogH3_exact : hsum (q11EdgeS002G039082P01LogY ^ 2) 3 3 = q11EdgeS002G039082P01LogH3 := by
  have hBridge1 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt2 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge6 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge8 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogH3 = N3.frac (219409749482317230586123446429331207660245684899485) (1535740499168717908844358702444814200404573415460623) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P01LogH4 = N3.frac (4937722073388615447263452) (44435610707305562359350849) := rfl
  have hInt19 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44435610707305562359350849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (219391499881245415549194100349259171486367630780089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (527993643354855879289 : Int) * (4937722073388615447263452 : Int) * (219391499881245415549194100349259171486367630780089 : Int) = (2607085867402148132763725724576596268293445628 : Int) * 4937290078589506928816761 * 44435610707305562359350849 := rfl
  have hBridge23 : ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH4) = N3.frac (2607085867402148132763725724576596268293445628) (219391499881245415549194100349259171486367630780089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219391499881245415549194100349259171486367630780089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1535740499168717908844358702444814200404573415460623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 219391499881245415549194100349259171486367630780089 + (2607085867402148132763725724576596268293445628 : Int) * 7) * (1535740499168717908844358702444814200404573415460623 : Int) = (219409749482317230586123446429331207660245684899485 : Int) * 7 * 219391499881245415549194100349259171486367630780089 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH4)) = N3.frac (219409749482317230586123446429331207660245684899485) (1535740499168717908844358702444814200404573415460623) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1535740499168717908844358702444814200404573415460623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1535740499168717908844358702444814200404573415460623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219409749482317230586123446429331207660245684899485 : Int) * 1535740499168717908844358702444814200404573415460623 = (219409749482317230586123446429331207660245684899485 : Int) * 1535740499168717908844358702444814200404573415460623 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH4)) = q11EdgeS002G039082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 3 2 q11EdgeS002G039082P01LogH4 q11EdgeS002G039082P01LogH3 q11EdgeS002G039082P01LogH4_exact hBridge32
theorem q11EdgeS002G039082P01LogH2_exact : hsum (q11EdgeS002G039082P01LogY ^ 2) 2 4 = q11EdgeS002G039082P01LogH2 := by
  have hBridge1 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt2 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge6 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge8 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogH2 = N3.frac (7582975564598891568833810888022422691598993187147809029578186505977469232928) (37911981649169039222213155309183493154824698384775555300169466785405889510515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P01LogH3 = N3.frac (219409749482317230586123446429331207660245684899485) (1535740499168717908844358702444814200404573415460623) := rfl
  have hInt19 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1535740499168717908844358702444814200404573415460623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7582396329833807844442631061836698630964939676955111060033893357081177902103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (527993643354855879289 : Int) * (219409749482317230586123446429331207660245684899485 : Int) * (7582396329833807844442631061836698630964939676955111060033893357081177902103 : Int) = (115846953016744878235965237144812126810702038539593908858629779258266165 : Int) * 4937290078589506928816761 * 1535740499168717908844358702444814200404573415460623 := rfl
  have hBridge23 : ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH3) = N3.frac (115846953016744878235965237144812126810702038539593908858629779258266165) (7582396329833807844442631061836698630964939676955111060033893357081177902103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7582396329833807844442631061836698630964939676955111060033893357081177902103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37911981649169039222213155309183493154824698384775555300169466785405889510515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7582396329833807844442631061836698630964939676955111060033893357081177902103 + (115846953016744878235965237144812126810702038539593908858629779258266165 : Int) * 5) * (37911981649169039222213155309183493154824698384775555300169466785405889510515 : Int) = (7582975564598891568833810888022422691598993187147809029578186505977469232928 : Int) * 5 * 7582396329833807844442631061836698630964939676955111060033893357081177902103 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH3)) = N3.frac (7582975564598891568833810888022422691598993187147809029578186505977469232928) (37911981649169039222213155309183493154824698384775555300169466785405889510515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37911981649169039222213155309183493154824698384775555300169466785405889510515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37911981649169039222213155309183493154824698384775555300169466785405889510515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7582975564598891568833810888022422691598993187147809029578186505977469232928 : Int) * 37911981649169039222213155309183493154824698384775555300169466785405889510515 = (7582975564598891568833810888022422691598993187147809029578186505977469232928 : Int) * 37911981649169039222213155309183493154824698384775555300169466785405889510515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH3)) = q11EdgeS002G039082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 2 3 q11EdgeS002G039082P01LogH3 q11EdgeS002G039082P01LogH2 q11EdgeS002G039082P01LogH3_exact hBridge32
theorem q11EdgeS002G039082P01LogH1_exact : hsum (q11EdgeS002G039082P01LogY ^ 2) 1 5 = q11EdgeS002G039082P01LogH1 := by
  have hBridge1 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt2 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge6 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge8 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogH1 = N3.frac (62398154048265740135383090295780601056778468938626833344746606114447072322975687136354451299931275497) (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P01LogH2 = N3.frac (7582975564598891568833810888022422691598993187147809029578186505977469232928) (37911981649169039222213155309183493154824698384775555300169466785405889510515) := rfl
  have hInt19 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37911981649169039222213155309183493154824698384775555300169466785405889510515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (527993643354855879289 : Int) * (7582975564598891568833810888022422691598993187147809029578186505977469232928 : Int) * (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 : Int) = (4003762895823414054793289960593314653605156630589739269807737753825306437566739775777609792028192 : Int) * 4937290078589506928816761 * 37911981649169039222213155309183493154824698384775555300169466785405889510515 := rfl
  have hBridge23 : ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH2) = N3.frac (4003762895823414054793289960593314653605156630589739269807737753825306437566739775777609792028192) (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 + (4003762895823414054793289960593314653605156630589739269807737753825306437566739775777609792028192 : Int) * 3) * (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 : Int) = (62398154048265740135383090295780601056778468938626833344746606114447072322975687136354451299931275497 : Int) * 3 * 187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH2)) = N3.frac (62398154048265740135383090295780601056778468938626833344746606114447072322975687136354451299931275497) (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62398154048265740135383090295780601056778468938626833344746606114447072322975687136354451299931275497 : Int) * 187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 = (62398154048265740135383090295780601056778468938626833344746606114447072322975687136354451299931275497 : Int) * 187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH2)) = q11EdgeS002G039082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 1 4 q11EdgeS002G039082P01LogH2 q11EdgeS002G039082P01LogH1 q11EdgeS002G039082P01LogH2_exact hBridge32
theorem q11EdgeS002G039082P01LogH0_exact : hsum (q11EdgeS002G039082P01LogY ^ 2) 0 6 = q11EdgeS002G039082P01LogH0 := by
  have hBridge1 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt2 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge6 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge8 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P01LogH0 = N3.frac (924207003326633188274068010001329125324521403413088725683164914916913193468816398791691422636977095469002740295906711659718948) (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P01LogH1 = N3.frac (62398154048265740135383090295780601056778468938626833344746606114447072322975687136354451299931275497) (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915) := rfl
  have hInt19 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (527993643354855879289 : Int) * (62398154048265740135383090295780601056778468938626833344746606114447072322975687136354451299931275497 : Int) * (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 : Int) = (32945828694561377786980045207142891488469421933499971364146234997052706428133065266773337736856825053303907402759235481633 : Int) * 4937290078589506928816761 * 187182450856109750163984891017460023226374591345988730816430395130079741049614361189736021070417741915 := rfl
  have hBridge23 : ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH1) = N3.frac (32945828694561377786980045207142891488469421933499971364146234997052706428133065266773337736856825053303907402759235481633) (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 + (32945828694561377786980045207142891488469421933499971364146234997052706428133065266773337736856825053303907402759235481633 : Int) * 1) * (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 : Int) = (924207003326633188274068010001329125324521403413088725683164914916913193468816398791691422636977095469002740295906711659718948 : Int) * 1 * 924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH1)) = N3.frac (924207003326633188274068010001329125324521403413088725683164914916913193468816398791691422636977095469002740295906711659718948) (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (924207003326633188274068010001329125324521403413088725683164914916913193468816398791691422636977095469002740295906711659718948 : Int) * 924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 = (924207003326633188274068010001329125324521403413088725683164914916913193468816398791691422636977095469002740295906711659718948 : Int) * 924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P01LogY ^ 2) * q11EdgeS002G039082P01LogH1)) = q11EdgeS002G039082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 0 5 q11EdgeS002G039082P01LogH1 q11EdgeS002G039082P01LogH0 q11EdgeS002G039082P01LogH1_exact hBridge32
theorem q11EdgeS002G039082P01LogP0_exact : (q11EdgeS002G039082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P01LogP0 := by
  have hBridge1 : q11EdgeS002G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P01LogP1_exact : (q11EdgeS002G039082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P01LogP1 := by
  have hBridge1 : q11EdgeS002G039082P01LogP1 = N3.frac (527993643354855879289) (4937290078589506928816761) := rfl
  have hBridge2 : q11EdgeS002G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt4 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge8 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge10 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (527993643354855879289 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 1 * 4937290078589506928816761 := rfl
  have hBridge15 : (q11EdgeS002G039082P01LogP0 * (q11EdgeS002G039082P01LogY ^ 2)) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527993643354855879289 : Int) * 4937290078589506928816761 = (527993643354855879289 : Int) * 4937290078589506928816761 := rfl
  have hBridge19 : (q11EdgeS002G039082P01LogP0 * (q11EdgeS002G039082P01LogY ^ 2)) = q11EdgeS002G039082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 0 q11EdgeS002G039082P01LogP0 q11EdgeS002G039082P01LogP1 q11EdgeS002G039082P01LogP0_exact hBridge19
theorem q11EdgeS002G039082P01LogP2_exact : (q11EdgeS002G039082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P01LogP2 := by
  have hBridge1 : q11EdgeS002G039082P01LogP2 = N3.frac (278777287423134746017457414719969339145521) (24376833320138379505466011149917685720707514531121) := rfl
  have hBridge2 : q11EdgeS002G039082P01LogP1 = N3.frac (527993643354855879289) (4937290078589506928816761) := rfl
  have hBridge3 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt4 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge8 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge10 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge9.trans hBridge8
  have hInt11 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24376833320138379505466011149917685720707514531121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (527993643354855879289 : Int) * (527993643354855879289 : Int) * (24376833320138379505466011149917685720707514531121 : Int) = (278777287423134746017457414719969339145521 : Int) * 4937290078589506928816761 * 4937290078589506928816761 := rfl
  have hBridge15 : (q11EdgeS002G039082P01LogP1 * (q11EdgeS002G039082P01LogY ^ 2)) = N3.frac (278777287423134746017457414719969339145521) (24376833320138379505466011149917685720707514531121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24376833320138379505466011149917685720707514531121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24376833320138379505466011149917685720707514531121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278777287423134746017457414719969339145521 : Int) * 24376833320138379505466011149917685720707514531121 = (278777287423134746017457414719969339145521 : Int) * 24376833320138379505466011149917685720707514531121 := rfl
  have hBridge19 : (q11EdgeS002G039082P01LogP1 * (q11EdgeS002G039082P01LogY ^ 2)) = q11EdgeS002G039082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 1 q11EdgeS002G039082P01LogP1 q11EdgeS002G039082P01LogP2 q11EdgeS002G039082P01LogP1_exact hBridge19
theorem q11EdgeS002G039082P01LogP3_exact : (q11EdgeS002G039082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P01LogP3 := by
  have hBridge1 : q11EdgeS002G039082P01LogP3 = N3.frac (147192635671124756483975843294110978068313591472607102381014569) (120355497298949330864168747013280930650237137729446207302125291382240919081) := rfl
  have hBridge2 : q11EdgeS002G039082P01LogP2 = N3.frac (278777287423134746017457414719969339145521) (24376833320138379505466011149917685720707514531121) := rfl
  have hBridge3 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt4 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge8 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge10 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge9.trans hBridge8
  have hInt11 : (24376833320138379505466011149917685720707514531121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120355497298949330864168747013280930650237137729446207302125291382240919081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278777287423134746017457414719969339145521 : Int) * (527993643354855879289 : Int) * (120355497298949330864168747013280930650237137729446207302125291382240919081 : Int) = (147192635671124756483975843294110978068313591472607102381014569 : Int) * 24376833320138379505466011149917685720707514531121 * 4937290078589506928816761 := rfl
  have hBridge15 : (q11EdgeS002G039082P01LogP2 * (q11EdgeS002G039082P01LogY ^ 2)) = N3.frac (147192635671124756483975843294110978068313591472607102381014569) (120355497298949330864168747013280930650237137729446207302125291382240919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120355497298949330864168747013280930650237137729446207302125291382240919081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120355497298949330864168747013280930650237137729446207302125291382240919081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147192635671124756483975843294110978068313591472607102381014569 : Int) * 120355497298949330864168747013280930650237137729446207302125291382240919081 = (147192635671124756483975843294110978068313591472607102381014569 : Int) * 120355497298949330864168747013280930650237137729446207302125291382240919081 := rfl
  have hBridge19 : (q11EdgeS002G039082P01LogP2 * (q11EdgeS002G039082P01LogY ^ 2)) = q11EdgeS002G039082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 2 q11EdgeS002G039082P01LogP2 q11EdgeS002G039082P01LogP3 q11EdgeS002G039082P01LogP2_exact hBridge19
theorem q11EdgeS002G039082P01LogP4_exact : (q11EdgeS002G039082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P01LogP4 := by
  have hBridge1 : q11EdgeS002G039082P01LogP4 = N3.frac (77716775983001082239404678714592027667349021386014772905227381995026237382414361441) (594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641) := rfl
  have hBridge2 : q11EdgeS002G039082P01LogP3 = N3.frac (147192635671124756483975843294110978068313591472607102381014569) (120355497298949330864168747013280930650237137729446207302125291382240919081) := rfl
  have hBridge3 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt4 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge8 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge10 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge9.trans hBridge8
  have hInt11 : (120355497298949330864168747013280930650237137729446207302125291382240919081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147192635671124756483975843294110978068313591472607102381014569 : Int) * (527993643354855879289 : Int) * (594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641 : Int) = (77716775983001082239404678714592027667349021386014772905227381995026237382414361441 : Int) * 120355497298949330864168747013280930650237137729446207302125291382240919081 * 4937290078589506928816761 := rfl
  have hBridge15 : (q11EdgeS002G039082P01LogP3 * (q11EdgeS002G039082P01LogY ^ 2)) = N3.frac (77716775983001082239404678714592027667349021386014772905227381995026237382414361441) (594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77716775983001082239404678714592027667349021386014772905227381995026237382414361441 : Int) * 594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641 = (77716775983001082239404678714592027667349021386014772905227381995026237382414361441 : Int) * 594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641 := rfl
  have hBridge19 : (q11EdgeS002G039082P01LogP3 * (q11EdgeS002G039082P01LogY ^ 2)) = q11EdgeS002G039082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 3 q11EdgeS002G039082P01LogP3 q11EdgeS002G039082P01LogP4 q11EdgeS002G039082P01LogP3_exact hBridge19
theorem q11EdgeS002G039082P01LogP5_exact : (q11EdgeS002G039082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P01LogP5 := by
  have hBridge1 : q11EdgeS002G039082P01LogP5 = N3.frac (41033963701057902361479960820864550416007498206893401777636636889734626658448265323714209537887512095449) (2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801) := rfl
  have hBridge2 : q11EdgeS002G039082P01LogP4 = N3.frac (77716775983001082239404678714592027667349021386014772905227381995026237382414361441) (594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641) := rfl
  have hBridge3 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt4 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge8 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge10 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge9.trans hBridge8
  have hInt11 : (594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77716775983001082239404678714592027667349021386014772905227381995026237382414361441 : Int) * (527993643354855879289 : Int) * (2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801 : Int) = (41033963701057902361479960820864550416007498206893401777636636889734626658448265323714209537887512095449 : Int) * 594230002717808730679317114341142930877379655066630891480731413111364257300363051395987368477516641 * 4937290078589506928816761 := rfl
  have hBridge15 : (q11EdgeS002G039082P01LogP4 * (q11EdgeS002G039082P01LogY ^ 2)) = N3.frac (41033963701057902361479960820864550416007498206893401777636636889734626658448265323714209537887512095449) (2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41033963701057902361479960820864550416007498206893401777636636889734626658448265323714209537887512095449 : Int) * 2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801 = (41033963701057902361479960820864550416007498206893401777636636889734626658448265323714209537887512095449 : Int) * 2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801 := rfl
  have hBridge19 : (q11EdgeS002G039082P01LogP4 * (q11EdgeS002G039082P01LogY ^ 2)) = q11EdgeS002G039082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 4 q11EdgeS002G039082P01LogP4 q11EdgeS002G039082P01LogP5 q11EdgeS002G039082P01LogP4_exact hBridge19
theorem q11EdgeS002G039082P01LogP6_exact : (q11EdgeS002G039082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P01LogP6 := by
  have hBridge1 : q11EdgeS002G039082P01LogP6 = N3.frac (21665671995812468091627918067290425404146124748615626434261292770574779272486611416052238856537948084393344694910177790255761) (14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561) := rfl
  have hBridge2 : q11EdgeS002G039082P01LogP5 = N3.frac (41033963701057902361479960820864550416007498206893401777636636889734626658448265323714209537887512095449) (2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801) := rfl
  have hBridge3 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hInt4 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge8 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge10 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge9.trans hBridge8
  have hInt11 : (2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41033963701057902361479960820864550416007498206893401777636636889734626658448265323714209537887512095449 : Int) * (527993643354855879289 : Int) * (14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561 : Int) = (21665671995812468091627918067290425404146124748615626434261292770574779272486611416052238856537948084393344694910177790255761 : Int) * 2933885896818852783797717555416260261692168044416365795910478630736241716705994494369602061267429329028410909169853817219801 * 4937290078589506928816761 := rfl
  have hBridge15 : (q11EdgeS002G039082P01LogP5 * (q11EdgeS002G039082P01LogY ^ 2)) = N3.frac (21665671995812468091627918067290425404146124748615626434261292770574779272486611416052238856537948084393344694910177790255761) (14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21665671995812468091627918067290425404146124748615626434261292770574779272486611416052238856537948084393344694910177790255761 : Int) * 14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561 = (21665671995812468091627918067290425404146124748615626434261292770574779272486611416052238856537948084393344694910177790255761 : Int) * 14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561 := rfl
  have hBridge19 : (q11EdgeS002G039082P01LogP5 * (q11EdgeS002G039082P01LogY ^ 2)) = q11EdgeS002G039082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01LogY ^ 2) 5 q11EdgeS002G039082P01LogP5 q11EdgeS002G039082P01LogP6 q11EdgeS002G039082P01LogP5_exact hBridge19
def q11EdgeS002G039082P01LogPositive : QI := ⟨((1546988071757 : Rat) / 1099511627776), ((1546988071759 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P01LogPositive_exact : logPos q11EdgeS002G039082P01LogArgument q11EdgeS002G039082P01LogK = q11EdgeS002G039082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P01LogArgument q11EdgeS002G039082P01LogK q11EdgeS002G039082P01LogDown q11EdgeS002G039082P01LogUp q11EdgeS002G039082P01LogY q11EdgeS002G039082P01LogH0 q11EdgeS002G039082P01LogP6 q11EdgeS002G039082P01LogPositive
    q11EdgeS002G039082P01LogDown_exact q11EdgeS002G039082P01LogUp_exact q11EdgeS002G039082P01LogY_exact q11EdgeS002G039082P01LogH0_exact q11EdgeS002G039082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P01LogDown = N3.frac (1122489740043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P01LogUp = N3.frac (280622435011) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G039082P01LogY = N3.frac (22978112267) (2222001367819) := rfl
  have hBridge7 : q11EdgeS002G039082P01LogH0 = N3.frac (924207003326633188274068010001329125324521403413088725683164914916913193468816398791691422636977095469002740295906711659718948) (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315) := rfl
  have hBridge8 : q11EdgeS002G039082P01LogP6 = N3.frac (21665671995812468091627918067290425404146124748615626434261292770574779272486611416052238856537948084393344694910177790255761) (14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1122489740043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122489740042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2222001367819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222001367818 rfl
  have hInt15 : (0 : Int) * 2222001367819 ≤ (22978112267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22978112267 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G039082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22978112267 : Int) * (924207003326633188274068010001329125324521403413088725683164914916913193468816398791691422636977095469002740295906711659718948 : Int) * (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 : Int) = (21236532280387019871289682698603819460923765615670349715979729686836334336619954375046128656173404885194321985049989221075819888811135116 : Int) * 2222001367819 * 924174057497938626896281029956121982433032933991155225711800768681916140762388265726424649299240238643949436388503952424237315 := rfl
  have hBridge21 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0) = N3.frac (21236532280387019871289682698603819460923765615670349715979729686836334336619954375046128656173404885194321985049989221075819888811135116) (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21236532280387019871289682698603819460923765615670349715979729686836334336619954375046128656173404885194321985049989221075819888811135116 : Int) * (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 : Int) = (42473064560774039742579365397207638921847531231340699431959459373672668673239908750092257312346809770388643970099978442151639777622270232 : Int) * 1 * 2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) = N3.frac (42473064560774039742579365397207638921847531231340699431959459373672668673239908750092257312346809770388643970099978442151639777622270232) (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32186680225699875151742990425863300046300590537356215457792774530841312011684382062700185848213661641873084845012668425830637198973954289424792945215850310342459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22978112267 : Int) * (21665671995812468091627918067290425404146124748615626434261292770574779272486611416052238856537948084393344694910177790255761 : Int) * (32186680225699875151742990425863300046300590537356215457792774530841312011684382062700185848213661641873084845012668425830637198973954289424792945215850310342459 : Int) = (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187 : Int) * 2222001367819 * 14485445730077399677319640501435620617970941712403552358090995337162088627350800129773223736243269107714211161326765054462730499017275361887589884561 := rfl
  have hBridge31 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) = N3.frac (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187) (32186680225699875151742990425863300046300590537356215457792774530841312011684382062700185848213661641873084845012668425830637198973954289424792945215850310342459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2222001367819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22978112267 : Int) * (22978112267 : Int) * (4937290078589506928816761 : Int) = (527993643354855879289 : Int) * 2222001367819 * 2222001367819 := rfl
  have hBridge36 : (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) = N3.frac (527993643354855879289) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G039082P01LogY ^ 2) = (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogY) := pow_two q11EdgeS002G039082P01LogY
  have hBridge38 : (q11EdgeS002G039082P01LogY ^ 2) = N3.frac (527993643354855879289) (4937290078589506928816761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4937290078589506928816761 - (527993643354855879289 : Int) * 1) * (4937290078589506928816761 : Int) = (4936762084946152072937472 : Int) * 1 * 4937290078589506928816761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2)) = N3.frac (4936762084946152072937472) (4937290078589506928816761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32186680225699875151742990425863300046300590537356215457792774530841312011684382062700185848213661641873084845012668425830637198973954289424792945215850310342459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4937290078589506928816761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32183238183144271461308359246262247015144812553405269518920959556324608534845114428331580187562340588327543901168160015480756388368403367881629205031377298259968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4936762084946152072937472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187 : Int) * 4937290078589506928816761 * (32183238183144271461308359246262247015144812553405269518920959556324608534845114428331580187562340588327543901168160015480756388368403367881629205031377298259968 : Int) = (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187 : Int) * 32186680225699875151742990425863300046300590537356215457792774530841312011684382062700185848213661641873084845012668425830637198973954289424792945215850310342459 * (4936762084946152072937472 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))) = N3.frac (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187) (32183238183144271461308359246262247015144812553405269518920959556324608534845114428331580187562340588327543901168160015480756388368403367881629205031377298259968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32183238183144271461308359246262247015144812553405269518920959556324608534845114428331580187562340588327543901168160015480756388368403367881629205031377298259968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187 : Int) * (16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984 : Int) = (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187 : Int) * 1 * 32183238183144271461308359246262247015144812553405269518920959556324608534845114428331580187562340588327543901168160015480756388368403367881629205031377298259968 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2)))) = N3.frac (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187) (16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G039082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G039082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G039082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G039082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((280622435011 : Int) * 1099511627776 - (1122489740043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G039082P01LogUp - q11EdgeS002G039082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1122489740043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1122489740043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1122489740043 : Int) = (1 : Int) * 1099511627776 * (1122489740043 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G039082P01LogUp - q11EdgeS002G039082P01LogDown) / q11EdgeS002G039082P01LogDown) = N3.frac (1) (1122489740043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((42473064560774039742579365397207638921847531231340699431959459373672668673239908750092257312346809770388643970099978442151639777622270232 : Int) * 16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984 - (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187 : Int) * 2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985) * (80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920 : Int) = (1664122339326185485483000430341687820838850964502386631771054273414401681038910711611045002592554335653912005911494528928655776569615448222619731174914584644569 : Int) * 2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 * 16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) = N3.frac (1664122339326185485483000430341687820838850964502386631771054273414401681038910711611045002592554335653912005911494528928655776569615448222619731174914584644569) (80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G039082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1664122339326185485483000430341687820838850964502386631771054273414401681038910711611045002592554335653912005911494528928655776569615448222619731174914584644569 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920) * (7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 : Int) = (10795853269482071712569568827340741913307056957026904125601391836077599211441197829452897328002031354583121332316881234449496468446448483986054824410852264297098074225467337353 : Int) * 80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) + ((q11EdgeS002G039082P01LogK : Rat) * L2.lo)) = N3.frac (10795853269482071712569568827340741913307056957026904125601391836077599211441197829452897328002031354583121332316881234449496468446448483986054824410852264297098074225467337353) (7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3831337878945746602536709434078838930374382446833960657014399947181501016052989812896616688995516736705659988234304763747709093853381353319241572027544916459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((42473064560774039742579365397207638921847531231340699431959459373672668673239908750092257312346809770388643970099978442151639777622270232 : Int) * 16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984 + (497836243459776845687781544141677055430658501746677017036988880494822752241941941372452190382228678029007864987274928745426854901520187 : Int) * 2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985) * (3831337878945746602536709434078838930374382446833960657014399947181501016052989812896616688995516736705659988234304763747709093853381353319241572027544916459520 : Int) = (79243920920294546927762162319243924695586087729420383263886122857115197514718146738088092896194131193967891925399921486449336507060253379614627878260171421259 : Int) * 2053516019863254781736451151206725158519013068897021650379570985900833282503880467913270808395349190104339629383529913773743014897859965985 * 16091619091572135730654179623131123507572406276702634759460479778162304267422557214165790093781170294163771950584080007740378194184201683940814602515688649129984 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) = N3.frac (79243920920294546927762162319243924695586087729420383263886122857115197514718146738088092896194131193967891925399921486449336507060253379614627878260171421259) (3831337878945746602536709434078838930374382446833960657014399947181501016052989812896616688995516736705659988234304763747709093853381353319241572027544916459520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3831337878945746602536709434078838930374382446833960657014399947181501016052989812896616688995516736705659988234304763747709093853381353319241572027544916459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1122489740043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((79243920920294546927762162319243924695586087729420383263886122857115197514718146738088092896194131193967891925399921486449336507060253379614627878260171421259 : Int) * 1122489740043 + (1 : Int) * 3831337878945746602536709434078838930374382446833960657014399947181501016052989812896616688995516736705659988234304763747709093853381353319241572027544916459520) * (80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920 : Int) = (1664122339397863731250114615497660863086571825991526197520274659736789181553981600489076581750611768550502676292431549221310020137095705266467687969783324963879 : Int) * 3831337878945746602536709434078838930374382446833960657014399947181501016052989812896616688995516736705659988234304763747709093853381353319241572027544916459520 * 1122489740043 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) + ((q11EdgeS002G039082P01LogUp - q11EdgeS002G039082P01LogDown) / q11EdgeS002G039082P01LogDown)) = N3.frac (1664122339397863731250114615497660863086571825991526197520274659736789181553981600489076581750611768550502676292431549221310020137095705266467687969783324963879) (80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G039082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1664122339397863731250114615497660863086571825991526197520274659736789181553981600489076581750611768550502676292431549221310020137095705266467687969783324963879 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920) * (7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 : Int) = (10795853269488907482788230171494307739680563756507385349740123263183446937129147552378050547399793939749885455405598573319954304890666266685759160456757449725595211869773223287 : Int) * 80458095457860678653270898115655617537862031383513173797302398890811521337112786070828950468905851470818859752920400038701890970921008419704073012578443245649920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) + ((q11EdgeS002G039082P01LogUp - q11EdgeS002G039082P01LogDown) / q11EdgeS002G039082P01LogDown)) + ((q11EdgeS002G039082P01LogK : Rat) * L2.hi)) = N3.frac (10795853269488907482788230171494307739680563756507385349740123263183446937129147552378050547399793939749885455405598573319954304890666266685759160456757449725595211869773223287) (7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1546988071757 : Int) * 7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 ≤ (10795853269482071712569568827340741913307056957026904125601391836077599211441197829452897328002031354583121332316881234449496468446448483986054824410852264297098074225467337353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6070325850463367793101944718532071464116075014204727720583784920503104556343782360520712924968117289771202116422541308706234797603946880484304914349985920758462527317557116928 rfl
  have hInt114 : (10795853269482071712569568827340741913307056957026904125601391836077599211441197829452897328002031354583121332316881234449496468446448483986054824410852264297098074225467337353 : Int) * 1099511627776 < ((1546988071757 : Int)+1) * 7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1602756068049041288669037844072414766530252136475163274184586555747689028204479860894706698302475540011175103056104019691696393928284299678513327968972671241537472682442883071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) + ((q11EdgeS002G039082P01LogK : Rat) * L2.lo))) = N3.frac (1546988071757) 1099511627776 := root129_rdn_cert (1546988071757 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1546988071759 : Int)-1) * 7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 < (10795853269488907482788230171494307739680563756507385349740123263183446937129147552378050547399793939749885455405598573319954304890666266685759160456757449725595211869773223287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5913252772173996673306264826628637291657689756106531790653534963797440253278920613346091730796177851901651018355988927465373685269082020080008561877031197405953268267679219711 rfl
  have hInt118 : (10795853269488907482788230171494307739680563756507385349740123263183446937129147552378050547399793939749885455405598573319954304890666266685759160456757449725595211869773223287 : Int) * 1099511627776 ≤ (1546988071759 : Int) * 7673081918512409081770982562604486230646327150679890994768371476250793584548262221415419623270592829782377219478645328397931191532231180162818242318958592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1759829146338412408464717735975848938988637394573359204114836512453353331269341608069327892474414977880726201122656400932557506263149160082809680441927394594046731732320780288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) + ((q11EdgeS002G039082P01LogUp - q11EdgeS002G039082P01LogDown) / q11EdgeS002G039082P01LogDown)) + ((q11EdgeS002G039082P01LogK : Rat) * L2.hi))) = N3.frac (1546988071759) 1099511627776 := root129_rup_cert (1546988071759 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G039082P01LogPositive.lo = N3.frac (1546988071757) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G039082P01LogPositive.hi = N3.frac (1546988071759) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1546988071757 : Int) * 1099511627776 = (1546988071757 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) + ((q11EdgeS002G039082P01LogK : Rat) * L2.lo))) = q11EdgeS002G039082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1546988071759 : Int) * 1099511627776 = (1546988071759 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P01LogY * q11EdgeS002G039082P01LogP6) / ((1 : Rat) - (q11EdgeS002G039082P01LogY ^ 2))))) + ((q11EdgeS002G039082P01LogUp - q11EdgeS002G039082P01LogDown) / q11EdgeS002G039082P01LogDown)) + ((q11EdgeS002G039082P01LogK : Rat) * L2.hi))) = q11EdgeS002G039082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G039082P01LogValue : QI := ⟨((1546988071757 : Rat) / 1099511627776), ((1546988071759 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G039082P01LogValue_exact : logI q11EdgeS002G039082P01LogArgument = q11EdgeS002G039082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P01LogArgument q11EdgeS002G039082P01LogK q11EdgeS002G039082P01LogPositive q11EdgeS002G039082P01LogValue q11EdgeS002G039082P01LogK_exact q11EdgeS002G039082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P01LogArgument = N3.frac (1622219349308820589797099655903997536404209) (397252859812207798741164849483943506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397252859812207798741164849483943506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397252859812207798741164849483943506249999 rfl
  have hInt7 : (0 : Int) * 397252859812207798741164849483943506250000 < (1622219349308820589797099655903997536404209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622219349308820589797099655903997536404208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P01LogPositive.lo = N3.frac (1546988071757) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082P01LogPositive.hi = N3.frac (1546988071759) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G039082P01LogValue.lo = N3.frac (1546988071757) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082P01LogValue.hi = N3.frac (1546988071759) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1546988071757 : Int) * 1099511627776 = (1546988071757 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082P01LogPositive.lo = q11EdgeS002G039082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1546988071759 : Int) * 1099511627776 = (1546988071759 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G039082P01LogPositive.hi = q11EdgeS002G039082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P01AtanMagnitude : Rat := ((1266851951744421985703 : Rat) / 131550300912500000000)
def q11EdgeS002G039082P01AtanReduced : Rat := ((131550300912500000000 : Rat) / 1266851951744421985703)
def q11EdgeS002G039082P01AtanRatio : Rat := ((131550300912500000000 : Rat) / 1266851951744421985703)
def q11EdgeS002G039082P01AtanDown : Rat := ((114173629595 : Rat) / 1099511627776)
def q11EdgeS002G039082P01AtanUp : Rat := ((28543407399 : Rat) / 274877906944)
def q11EdgeS002G039082P01AtanIndex : Nat := 0
theorem q11EdgeS002G039082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P01AtanArgument = q11EdgeS002G039082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P01AtanArgument = N3.frac (1266851951744421985703) (131550300912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131550300912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131550300912499999999 rfl
  have hInt5 : (0 : Int) * 131550300912500000000 ≤ (1266851951744421985703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266851951744421985703 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P01AtanMagnitude = N3.frac (1266851951744421985703) (131550300912500000000) := rfl
  have hInt8 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266851951744421985703 : Int) * 131550300912500000000 = (1266851951744421985703 : Int) * 131550300912500000000 := rfl
  have hBridge11 : q11EdgeS002G039082P01AtanArgument = q11EdgeS002G039082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P01AtanMagnitude = q11EdgeS002G039082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P01AtanMagnitude = N3.frac (1266851951744421985703) (131550300912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131550300912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131550300912499999999 rfl
  have hInt5 : (1 : Int) * 131550300912500000000 < (1266851951744421985703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135301650831921985702 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131550300912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131550300912500000000 * (1266851951744421985703 : Int) = (131550300912500000000 : Int) * 1 * (1266851951744421985703 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P01AtanMagnitude) = N3.frac (131550300912500000000) (1266851951744421985703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P01AtanReduced = N3.frac (131550300912500000000) (1266851951744421985703) := rfl
  have hInt14 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131550300912500000000 : Int) * 1266851951744421985703 = (131550300912500000000 : Int) * 1266851951744421985703 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P01AtanMagnitude) = q11EdgeS002G039082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P01AtanIndex_exact : atIdx q11EdgeS002G039082P01AtanReduced = q11EdgeS002G039082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P01AtanReduced = N3.frac (131550300912500000000) (1266851951744421985703) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1266851951744421985703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266851951744421985702 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (131550300912500000000 : Int) * 8 < (1 : Int) * 1266851951744421985703 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214449544444421985702 rfl
  have hBridge13 : q11EdgeS002G039082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082P01AtanIndex]
theorem q11EdgeS002G039082P01AtanRatio_exact : (q11EdgeS002G039082P01AtanReduced - (q11EdgeS002G039082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P01AtanReduced * ((q11EdgeS002G039082P01AtanIndex : Rat) / 4)) = q11EdgeS002G039082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P01AtanReduced = N3.frac (131550300912500000000) (1266851951744421985703) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131550300912500000000 : Int) * 1 - (0 : Int) * 1266851951744421985703) * (1266851951744421985703 : Int) = (131550300912500000000 : Int) * 1266851951744421985703 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082P01AtanReduced - ((q11EdgeS002G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (131550300912500000000) (1266851951744421985703) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131550300912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1266851951744421985703 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082P01AtanReduced * ((q11EdgeS002G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P01AtanReduced * ((q11EdgeS002G039082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (131550300912500000000 : Int) * 1 * (1266851951744421985703 : Int) = (131550300912500000000 : Int) * 1266851951744421985703 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P01AtanReduced - ((q11EdgeS002G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P01AtanReduced * ((q11EdgeS002G039082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (131550300912500000000) (1266851951744421985703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P01AtanRatio = N3.frac (131550300912500000000) (1266851951744421985703) := rfl
  have hInt35 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1266851951744421985703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (131550300912500000000 : Int) * 1266851951744421985703 = (131550300912500000000 : Int) * 1266851951744421985703 := rfl
  have hBridge38 : ((q11EdgeS002G039082P01AtanReduced - ((q11EdgeS002G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P01AtanReduced * ((q11EdgeS002G039082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P01AtanDown_exact : rdn q11EdgeS002G039082P01AtanRatio = q11EdgeS002G039082P01AtanDown := by
  have hBridge1 : q11EdgeS002G039082P01AtanRatio = N3.frac (131550300912500000000) (1266851951744421985703) := rfl
  have hInt2 : 0 < (1266851951744421985703 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114173629595 : Int) * 1266851951744421985703 ≤ (131550300912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555043242571292319715 rfl
  have hInt4 : (131550300912500000000 : Int) * 1099511627776 < ((114173629595 : Int)+1) * 1266851951744421985703 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711808709173129665987 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P01AtanRatio) = N3.frac (114173629595) 1099511627776 := root129_rdn_cert (114173629595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114173629595 : Int) * 1099511627776 = (114173629595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P01AtanRatio) = q11EdgeS002G039082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P01AtanUp_exact : rup q11EdgeS002G039082P01AtanRatio = q11EdgeS002G039082P01AtanUp := by
  have hBridge1 : q11EdgeS002G039082P01AtanRatio = N3.frac (131550300912500000000) (1266851951744421985703) := rfl
  have hInt2 : 0 < (1266851951744421985703 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114173629596 : Int)-1) * 1266851951744421985703 < (131550300912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555043242571292319714 rfl
  have hInt4 : (131550300912500000000 : Int) * 1099511627776 ≤ (114173629596 : Int) * 1266851951744421985703 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 711808709173129665988 rfl
  have hBridge5 : (rup q11EdgeS002G039082P01AtanRatio) = N3.frac (114173629596) 1099511627776 := root129_rup_cert (114173629596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P01AtanUp = N3.frac (28543407399) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114173629596 : Int) * 274877906944 = (28543407399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P01AtanRatio) = q11EdgeS002G039082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P01AtanH0 : Rat := ((1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G039082P01AtanH1 : Rat := ((490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G039082P01AtanH2 : Rat := ((1215072878084182164084399024026700263258605280630054363878813552906196174893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G039082P01AtanH3 : Rat := ((143485917217405823278699649788413249715087387077199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G039082P01AtanH4 : Rat := ((13180863456506854582991711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G039082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P01AtanP1 : Rat := ((13035617694896259864025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082P01AtanP2 : Rat := ((169927328687492479520615929860562111489200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082P01AtanP3 : Rat := ((2215107692685129807034457144481963743795700692419236592418445015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082P01AtanP4 : Rat := ((28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082P01AtanP5 : Rat := ((376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082P01AtanP6 : Rat := ((4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082P01AtanH6_exact : hsum (-q11EdgeS002G039082P01AtanDown ^ 2) 6 0 = q11EdgeS002G039082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge8 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (-13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P01AtanH5_exact : hsum (-q11EdgeS002G039082P01AtanDown ^ 2) 5 1 = q11EdgeS002G039082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge8 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (-13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13035617694896259864025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH6)) = q11EdgeS002G039082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P01AtanDown ^ 2) 5 0 q11EdgeS002G039082P01AtanH6 q11EdgeS002G039082P01AtanH5 q11EdgeS002G039082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ab6c4699c4a6a35c : q11EdgeS002G039082P01AtanH4 = N3.frac (13180863456506854582991711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanH4_exact : hsum (-q11EdgeS002G039082P01AtanDown ^ 2) 4 2 = q11EdgeS002G039082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge8 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (-13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P01AtanH4 = N3.frac (13180863456506854582991711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab6c4699c4a6a35c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13035617694896259864025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13035617694896259864025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH5) = N3.frac (-13035617694896259864025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13035617694896259864025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13180863456506854582991711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH5)) = N3.frac (13180863456506854582991711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13180863456506854582991711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13180863456506854582991711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH5)) = q11EdgeS002G039082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P01AtanDown ^ 2) 4 1 q11EdgeS002G039082P01AtanH5 q11EdgeS002G039082P01AtanH4 q11EdgeS002G039082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_907c46175d531593 : q11EdgeS002G039082P01AtanH3 = N3.frac (143485917217405823278699649788413249715087387077199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanH3_exact : hsum (-q11EdgeS002G039082P01AtanDown ^ 2) 3 3 = q11EdgeS002G039082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge8 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (-13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P01AtanH3 = N3.frac (143485917217405823278699649788413249715087387077199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_907c46175d531593
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P01AtanH4 = N3.frac (13180863456506854582991711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab6c4699c4a6a35c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13035617694896259864025 : Int) * (13180863456506854582991711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-171820696907652231923592664356967032978562096775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH4) = N3.frac (-171820696907652231923592664356967032978562096775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-171820696907652231923592664356967032978562096775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143485917217405823278699649788413249715087387077199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH4)) = N3.frac (143485917217405823278699649788413249715087387077199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143485917217405823278699649788413249715087387077199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143485917217405823278699649788413249715087387077199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH4)) = q11EdgeS002G039082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P01AtanDown ^ 2) 3 2 q11EdgeS002G039082P01AtanH4 q11EdgeS002G039082P01AtanH3 q11EdgeS002G039082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bba902cdf5693548 : q11EdgeS002G039082P01AtanH2 = N3.frac (1215072878084182164084399024026700263258605280630054363878813552906196174893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanH2_exact : hsum (-q11EdgeS002G039082P01AtanDown ^ 2) 2 4 = q11EdgeS002G039082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge8 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (-13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P01AtanH2 = N3.frac (1215072878084182164084399024026700263258605280630054363878813552906196174893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bba902cdf5693548
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P01AtanH3 = N3.frac (143485917217405823278699649788413249715087387077199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_907c46175d531593
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13035617694896259864025 : Int) * (143485917217405823278699649788413249715087387077199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1870427561447635263365228797628453641968211980949914819891908917917865975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH3) = N3.frac (-1870427561447635263365228797628453641968211980949914819891908917917865975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1870427561447635263365228797628453641968211980949914819891908917917865975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215072878084182164084399024026700263258605280630054363878813552906196174893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH3)) = N3.frac (1215072878084182164084399024026700263258605280630054363878813552906196174893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215072878084182164084399024026700263258605280630054363878813552906196174893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215072878084182164084399024026700263258605280630054363878813552906196174893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH3)) = q11EdgeS002G039082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P01AtanDown ^ 2) 2 3 q11EdgeS002G039082P01AtanH3 q11EdgeS002G039082P01AtanH2 q11EdgeS002G039082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5138574e8a96d5f : q11EdgeS002G039082P01AtanH1 = N3.frac (490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanH1_exact : hsum (-q11EdgeS002G039082P01AtanDown ^ 2) 1 5 = q11EdgeS002G039082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge8 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (-13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P01AtanH1 = N3.frac (490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5138574e8a96d5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P01AtanH2 = N3.frac (1215072878084182164084399024026700263258605280630054363878813552906196174893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bba902cdf5693548
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13035617694896259864025 : Int) * (1215072878084182164084399024026700263258605280630054363878813552906196174893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3167845102028538178429999547168879757613269235972112281237843182497879857235268776806315059784865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH2) = N3.frac (-3167845102028538178429999547168879757613269235972112281237843182497879857235268776806315059784865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3167845102028538178429999547168879757613269235972112281237843182497879857235268776806315059784865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH2)) = N3.frac (490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH2)) = q11EdgeS002G039082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P01AtanDown ^ 2) 1 4 q11EdgeS002G039082P01AtanH2 q11EdgeS002G039082P01AtanH1 q11EdgeS002G039082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0732d57fe6b44d90 : q11EdgeS002G039082P01AtanH0 = N3.frac (1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanH0_exact : hsum (-q11EdgeS002G039082P01AtanDown ^ 2) 0 6 = q11EdgeS002G039082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge8 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (-13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P01AtanH0 = N3.frac (1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0732d57fe6b44d90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P01AtanH1 = N3.frac (490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5138574e8a96d5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13035617694896259864025 : Int) * (490245160195701690854820014577997658715611475428414677576528768224434876798092698278497927022564191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-6390648485084340524668723707053287795325322962481310898498104017712522133480259986492917106376090409104883308932494128775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH1) = N3.frac (-6390648485084340524668723707053287795325322962481310898498104017712522133480259986492917106376090409104883308932494128775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-6390648485084340524668723707053287795325322962481310898498104017712522133480259986492917106376090409104883308932494128775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH1)) = N3.frac (1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P01AtanDown ^ 2)) * q11EdgeS002G039082P01AtanH1)) = q11EdgeS002G039082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P01AtanDown ^ 2) 0 5 q11EdgeS002G039082P01AtanH1 q11EdgeS002G039082P01AtanH0 q11EdgeS002G039082P01AtanH1_exact hBridge33
theorem q11EdgeS002G039082P01AtanP0_exact : (q11EdgeS002G039082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_563f030d19a84c85 : q11EdgeS002G039082P01AtanP1 = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanP1_exact : (q11EdgeS002G039082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P01AtanP1 = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_563f030d19a84c85
  have hBridge2 : q11EdgeS002G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge10 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13035617694896259864025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P01AtanP0 * (q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13035617694896259864025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13035617694896259864025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P01AtanP0 * (q11EdgeS002G039082P01AtanDown ^ 2)) = q11EdgeS002G039082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01AtanDown ^ 2) 0 q11EdgeS002G039082P01AtanP0 q11EdgeS002G039082P01AtanP1 q11EdgeS002G039082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b83e0502e73d0d8f : q11EdgeS002G039082P01AtanP2 = N3.frac (169927328687492479520615929860562111489200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanP2_exact : (q11EdgeS002G039082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P01AtanP2 = N3.frac (169927328687492479520615929860562111489200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b83e0502e73d0d8f
  have hBridge2 : q11EdgeS002G039082P01AtanP1 = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_563f030d19a84c85
  have hBridge3 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge10 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13035617694896259864025 : Int) * (13035617694896259864025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (169927328687492479520615929860562111489200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P01AtanP1 * (q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (169927328687492479520615929860562111489200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169927328687492479520615929860562111489200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (169927328687492479520615929860562111489200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P01AtanP1 * (q11EdgeS002G039082P01AtanDown ^ 2)) = q11EdgeS002G039082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01AtanDown ^ 2) 1 q11EdgeS002G039082P01AtanP1 q11EdgeS002G039082P01AtanP2 q11EdgeS002G039082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5124b19bc7ebb9d0 : q11EdgeS002G039082P01AtanP3 = N3.frac (2215107692685129807034457144481963743795700692419236592418445015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanP3_exact : (q11EdgeS002G039082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P01AtanP3 = N3.frac (2215107692685129807034457144481963743795700692419236592418445015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5124b19bc7ebb9d0
  have hBridge2 : q11EdgeS002G039082P01AtanP2 = N3.frac (169927328687492479520615929860562111489200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b83e0502e73d0d8f
  have hBridge3 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge10 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169927328687492479520615929860562111489200625 : Int) * (13035617694896259864025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2215107692685129807034457144481963743795700692419236592418445015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P01AtanP2 * (q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (2215107692685129807034457144481963743795700692419236592418445015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2215107692685129807034457144481963743795700692419236592418445015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2215107692685129807034457144481963743795700692419236592418445015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P01AtanP2 * (q11EdgeS002G039082P01AtanDown ^ 2)) = q11EdgeS002G039082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01AtanDown ^ 2) 2 q11EdgeS002G039082P01AtanP2 q11EdgeS002G039082P01AtanP3 q11EdgeS002G039082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef5890e2083077a1 : q11EdgeS002G039082P01AtanP4 = N3.frac (28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanP4_exact : (q11EdgeS002G039082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P01AtanP4 = N3.frac (28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef5890e2083077a1
  have hBridge2 : q11EdgeS002G039082P01AtanP3 = N3.frac (2215107692685129807034457144481963743795700692419236592418445015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5124b19bc7ebb9d0
  have hBridge3 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge10 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2215107692685129807034457144481963743795700692419236592418445015625 : Int) * (13035617694896259864025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P01AtanP3 * (q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P01AtanP3 * (q11EdgeS002G039082P01AtanDown ^ 2)) = q11EdgeS002G039082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01AtanDown ^ 2) 3 q11EdgeS002G039082P01AtanP3 q11EdgeS002G039082P01AtanP4 q11EdgeS002G039082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c2be956002be058 : q11EdgeS002G039082P01AtanP5 = N3.frac (376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanP5_exact : (q11EdgeS002G039082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P01AtanP5 = N3.frac (376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c2be956002be058
  have hBridge2 : q11EdgeS002G039082P01AtanP4 = N3.frac (28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef5890e2083077a1
  have hBridge3 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge10 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28875297034867104602711881148285978091292813271307566830069411434262616344356001500390625 : Int) * (13035617694896259864025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P01AtanP4 * (q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P01AtanP4 * (q11EdgeS002G039082P01AtanDown ^ 2)) = q11EdgeS002G039082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01AtanDown ^ 2) 4 q11EdgeS002G039082P01AtanP4 q11EdgeS002G039082P01AtanP5 q11EdgeS002G039082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c53c463028a81683 : q11EdgeS002G039082P01AtanP6 = N3.frac (4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanP6_exact : (q11EdgeS002G039082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P01AtanP6 = N3.frac (4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c53c463028a81683
  have hBridge2 : q11EdgeS002G039082P01AtanP5 = N3.frac (376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c2be956002be058
  have hBridge3 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114173629595 : Int) * (114173629595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13035617694896259864025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P01AtanDown ^ 2) = (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanDown) := pow_two q11EdgeS002G039082P01AtanDown
  have hBridge10 : (q11EdgeS002G039082P01AtanDown ^ 2) = N3.frac (13035617694896259864025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (376407332973099133491811315135793736023167695600411166545142146221711290434604682944515831642651547546884765625 : Int) * (13035617694896259864025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P01AtanP5 * (q11EdgeS002G039082P01AtanDown ^ 2)) = N3.frac (4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P01AtanP5 * (q11EdgeS002G039082P01AtanDown ^ 2)) = q11EdgeS002G039082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P01AtanDown ^ 2) 5 q11EdgeS002G039082P01AtanP5 q11EdgeS002G039082P01AtanP6 q11EdgeS002G039082P01AtanP5_exact hBridge19
def q11EdgeS002G039082P01AtanSeries : QI := ⟨((3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Rat) / (9009 * 2 ^ 520)), ((3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G039082P01AtanShifted : QI := ⟨((3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Rat) / (9009 * 2 ^ 520)), ((3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G039082P01AtanPositive : QI := ⟨((4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G039082P01AtanValue : QI := ⟨((1613342932751 : Rat) / 1099511627776), ((1613342932753 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9250dbaaa4654e41 : q11EdgeS002G039082P01AtanSeries.lo = N3.frac (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c341cbe9010fef0f : q11EdgeS002G039082P01AtanSeries.hi = N3.frac (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanSeries_exact : atser q11EdgeS002G039082P01AtanRatio = q11EdgeS002G039082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P01AtanRatio q11EdgeS002G039082P01AtanDown q11EdgeS002G039082P01AtanUp q11EdgeS002G039082P01AtanH0 q11EdgeS002G039082P01AtanP6 q11EdgeS002G039082P01AtanSeries
    q11EdgeS002G039082P01AtanDown_exact q11EdgeS002G039082P01AtanUp_exact q11EdgeS002G039082P01AtanH0_exact q11EdgeS002G039082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P01AtanDown = N3.frac (114173629595) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P01AtanUp = N3.frac (28543407399) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G039082P01AtanH0 = N3.frac (1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0732d57fe6b44d90
  have hBridge7 : q11EdgeS002G039082P01AtanP6 = N3.frac (4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c53c463028a81683
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114173629595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114173629595 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (114173629595 : Int) * (1783108517029143312106883262491033941115160791468170583493148830064956279924190687891851312716759426775976014868181518780793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (203583971350975158336662768661556466201455409443953944432021795744043918093933682279512483196937803941444810566163969476502795982368835 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanH0) = N3.frac (203583971350975158336662768661556466201455409443953944432021795744043918093933682279512483196937803941444810566163969476502795982368835) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114173629595 : Int) * (4906702090192839475630406312059778970792532924956496779399632913894715673545873383554516671514553594166156013755119731101406494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (560215986978689536411920039392463185708836977765824994779984114789985796139267487934722750942754929712102649599458765213647986445539256591796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanP6) = N3.frac (560215986978689536411920039392463185708836977765824994779984114789985796139267487934722750942754929712102649599458765213647986445539256591796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (560215986978689536411920039392463185708836977765824994779984114789985796139267487934722750942754929712102649599458765213647986445539256591796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (560215986978689536411920039392463185708836977765824994779984114789985796139267487934722750942754929712102649599458765213647986445539256591796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanP6) / (13 : Rat)) = N3.frac (560215986978689536411920039392463185708836977765824994779984114789985796139267487934722750942754929712102649599458765213647986445539256591796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((203583971350975158336662768661556466201455409443953944432021795744043918093933682279512483196937803941444810566163969476502795982368835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (560215986978689536411920039392463185708836977765824994779984114789985796139267487934722750942754929712102649599458765213647986445539256591796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanH0) - ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanP6) / (13 : Rat))) = N3.frac (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((203583971350975158336662768661556466201455409443953944432021795744043918093933682279512483196937803941444810566163969476502795982368835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (560215986978689536411920039392463185708836977765824994779984114789985796139267487934722750942754929712102649599458765213647986445539256591796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3199532952536812994142560853955939664735960023165192678093929862852987623397375586894387844977481597788764071007089629449190620383951984177313286680306712758855 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanH0) + ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanP6) / (13 : Rat))) = N3.frac (3199532952536812994142560853955939664735960023165192678093929862852987623397375586894387844977481597788764071007089629449190620383951984177313286680306712758855) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28543407399 : Int) * 1099511627776 - (114173629595 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G039082P01AtanUp - q11EdgeS002G039082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3199532952536812994142560853955939664735960023165192678093929862852987623397375586894387844977481597788764071007089629449190620383951984177313286680306712758855 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanH0) + ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P01AtanUp - q11EdgeS002G039082P01AtanDown)) = N3.frac (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082P01AtanSeries.lo = N3.frac (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9250dbaaa4654e41
  have hBridge52 : q11EdgeS002G039082P01AtanSeries.hi = N3.frac (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c341cbe9010fef0f
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanH0) - ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanP6) / (13 : Rat))) = q11EdgeS002G039082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanH0) + ((q11EdgeS002G039082P01AtanDown * q11EdgeS002G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P01AtanUp - q11EdgeS002G039082P01AtanDown)) = q11EdgeS002G039082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f9b25a265752877 : q11EdgeS002G039082P01AtanShifted.lo = N3.frac (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_967cdf7800b0f2f7 : q11EdgeS002G039082P01AtanShifted.hi = N3.frac (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanShifted_exact : atanS q11EdgeS002G039082P01AtanReduced = q11EdgeS002G039082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P01AtanReduced q11EdgeS002G039082P01AtanRatio q11EdgeS002G039082P01AtanIndex q11EdgeS002G039082P01AtanSeries q11EdgeS002G039082P01AtanShifted
    q11EdgeS002G039082P01AtanIndex_exact q11EdgeS002G039082P01AtanRatio_exact q11EdgeS002G039082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P01AtanSeries.lo = N3.frac (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9250dbaaa4654e41
  have hBridge5 : q11EdgeS002G039082P01AtanSeries.hi = N3.frac (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c341cbe9010fef0f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082P01AtanSeries.lo) = N3.frac (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082P01AtanSeries.hi) = N3.frac (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082P01AtanShifted.lo = N3.frac (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f9b25a265752877
  have hBridge17 : q11EdgeS002G039082P01AtanShifted.hi = N3.frac (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_967cdf7800b0f2f7
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082P01AtanSeries.lo) = q11EdgeS002G039082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082P01AtanSeries.hi) = q11EdgeS002G039082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d09c1276f4d0e141 : q11EdgeS002G039082P01AtanPositive.lo = N3.frac (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f66a78b673deef60 : q11EdgeS002G039082P01AtanPositive.hi = N3.frac (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P01AtanPositive_exact : atanP q11EdgeS002G039082P01AtanMagnitude = q11EdgeS002G039082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P01AtanMagnitude q11EdgeS002G039082P01AtanReduced q11EdgeS002G039082P01AtanShifted q11EdgeS002G039082P01AtanPositive
    q11EdgeS002G039082P01AtanReduced_exact q11EdgeS002G039082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P01AtanMagnitude = N3.frac (1266851951744421985703) (131550300912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131550300912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131550300912499999999 rfl
  have hInt7 : (1 : Int) * 131550300912500000000 < (1266851951744421985703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135301650831921985702 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P01AtanShifted.lo = N3.frac (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f9b25a265752877
  have hBridge24 : q11EdgeS002G039082P01AtanShifted.hi = N3.frac (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_967cdf7800b0f2f7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3199532952564936826832357627968456474179166658413681798761198587951077768446640560889415113449145435471263070175268510271663372649617074990207994842631080954439 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P01AtanShifted.hi) = N3.frac (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3199532952536036534784608390258472743561362069189800230042746429410222565414276666580938820239204072055957412674508655176845770535365868068099769270670482290105 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P01AtanShifted.lo) = N3.frac (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P01AtanPositive.lo = N3.frac (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d09c1276f4d0e141
  have hBridge46 : q11EdgeS002G039082P01AtanPositive.hi = N3.frac (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f66a78b673deef60
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P01AtanShifted.hi) = q11EdgeS002G039082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P01AtanShifted.lo) = q11EdgeS002G039082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P01AtanValue_exact : atanI q11EdgeS002G039082P01AtanArgument = q11EdgeS002G039082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P01AtanArgument q11EdgeS002G039082P01AtanMagnitude q11EdgeS002G039082P01AtanPositive q11EdgeS002G039082P01AtanValue
    q11EdgeS002G039082P01AtanMagnitude_exact q11EdgeS002G039082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P01AtanArgument = N3.frac (1266851951744421985703) (131550300912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131550300912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131550300912499999999 rfl
  have hInt7 : (0 : Int) * 131550300912500000000 ≤ (1266851951744421985703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266851951744421985703 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P01AtanPositive.lo = N3.frac (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d09c1276f4d0e141
  have hBridge10 : q11EdgeS002G039082P01AtanPositive.hi = N3.frac (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f66a78b673deef60
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1613342932751 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 448686857562320651767287126911892548834803653565494721817411022704887515447782508541375294912504467101316473384091346418630287355967717058772123189215115200112748749737951232 rfl
  have hInt13 : (4327143355556435702405387256230995142990809176081589302631977071189408744972812164238169485757977363917705937273004636991208805752772427402209329106318016661258572233782718057 : Int) * 1099511627776 < ((1613342932751 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2500310741091313558927595470960091527397169165714702347028086170812919421733188797952962731263902588075917340346427521553573539066220433542971547316053723199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P01AtanPositive.lo) = N3.frac (1613342932751) 1099511627776 := root129_rdn_cert (1613342932751 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1613342932753 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 530104538547042659186657045765471533902119040960107247898279145715363643571312870645558466674546940319740334069373667460689713555428347749023381548526200505878453218101428223 rfl
  have hInt17 : (4327143355559191849046390067949962140893057983032272157041614809902514213638454969105721545843084697277351399977430207031844273118758854189323406249670927349144114011602030999 : Int) * 1099511627776 ≤ (1613342932753 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2418893060106591551508225552106512542329853778320089820947218047802443293609658435848779559501860114857493479661145200511514112866759802852720288956742637894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G039082P01AtanPositive.hi) = N3.frac (1613342932753) 1099511627776 := root129_rup_cert (1613342932753 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P01AtanValue.lo = N3.frac (1613342932751) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G039082P01AtanValue.hi = N3.frac (1613342932753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613342932751 : Int) * 1099511627776 = (1613342932751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P01AtanPositive.lo) = q11EdgeS002G039082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613342932753 : Int) * 1099511627776 = (1613342932753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P01AtanPositive.hi) = q11EdgeS002G039082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P01 : EV := ⟨⟨((-318557274573 : Rat) / 1099511627776), ((-318557274569 : Rat) / 1099511627776)⟩, ⟨((1546988071757 : Rat) / 2199023255552), ((1546988071759 : Rat) / 2199023255552)⟩, ⟨((1613342932751 : Rat) / 1099511627776), ((1613342932753 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G039082P01AtU_exact : edge q11EdgeS002G039082P01U q11EdgeS002G039082Y = q11EdgeS002G039082P01 := by
  refine q11Edge082_exact q11EdgeS002G039082P01U q11EdgeS002G039082Y q11EdgeS002G039082P01LogArgument q11EdgeS002G039082P01AtanArgument q11EdgeS002G039082P01LogValue q11EdgeS002G039082P01AtanValue q11EdgeS002G039082P01
    q11EdgeS002G039082P01LogArgument_exact q11EdgeS002G039082P01AtanArgument_exact q11EdgeS002G039082P01LogValue_exact q11EdgeS002G039082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P01U = N3.frac (1266851951744421985703) (630279985254337422500) := rfl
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
  have hInt17 : 0 < (630279985254337422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630279985254337422499 rfl
  have hInt18 : (0 : Int) * 630279985254337422500 ≤ (1266851951744421985703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266851951744421985703 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P01LogValue.lo = N3.frac (1546988071757) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082P01LogValue.hi = N3.frac (1546988071759) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1546988071757 : Int) * (2199023255552 : Int) = (1546988071757 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.lo) = N3.frac (1546988071757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1546988071759 : Int) * (2199023255552 : Int) = (1546988071759 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.hi) = N3.frac (1546988071759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P01AtanValue.lo = N3.frac (1613342932751) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G039082P01AtanValue.hi = N3.frac (1613342932753) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1546988071757 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652035183795 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.lo) - (1 : Rat)) = N3.frac (-652035183795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (9558623069539721610721755136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1266851951744421985703 : Int) * (-652035183795 : Int) * (9558623069539721610721755136000 : Int) = (-5696772725494680415957892877813 : Int) * 630279985254337422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.lo) - (1 : Rat))) = N3.frac (-5696772725494680415957892877813) (9558623069539721610721755136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (1613342932751 : Int) * (4331251078385186354858295296 : Int) = (1326473426740308133970546875 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P01AtanValue.lo) = N3.frac (1326473426740308133970546875) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9558623069539721610721755136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (277200069016651926710930898944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5696772725494680415957892877813 : Int) * 4331251078385186354858295296 + (1326473426740308133970546875 : Int) * 9558623069539721610721755136000) * (277200069016651926710930898944000 : Int) = (-80312109727966011488663893456577 : Int) * 9558623069539721610721755136000 * 4331251078385186354858295296 := rfl
  have hBridge57 : ((q11EdgeS002G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P01AtanValue.lo)) = N3.frac (-80312109727966011488663893456577) (277200069016651926710930898944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1546988071759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652035183793 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.hi) - (1 : Rat)) = N3.frac (-652035183793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630279985254337422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1266851951744421985703 : Int) * (-652035183793 : Int) * (1386000345083259633554654494720000 : Int) = (-826032045194194956410405623311479 : Int) * 630279985254337422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.hi) - (1 : Rat))) = N3.frac (-826032045194194956410405623311479) (1386000345083259633554654494720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (1613342932753 : Int) * (4331251078385186354858295296 : Int) = (1326473426741952512731953125 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P01AtanValue.hi) = N3.frac (1326473426741952512731953125) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386000345083259633554654494720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-826032045194194956410405623311479 : Int) * 4331251078385186354858295296 + (1326473426741952512731953125 : Int) * 1386000345083259633554654494720000) * (1386000345083259633554654494720000 : Int) = (-401560548636770152336180623311479 : Int) * 1386000345083259633554654494720000 * 4331251078385186354858295296 := rfl
  have hBridge77 : ((q11EdgeS002G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P01AtanValue.hi)) = N3.frac (-401560548636770152336180623311479) (1386000345083259633554654494720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (277200069016651926710930898944000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-318557274573 : Int) * 277200069016651926710930898944000 ≤ (-80312109727966011488663893456577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271504084920332709534711307829248 rfl
  have hInt80 : (-80312109727966011488663893456577 : Int) * 1099511627776 < ((-318557274573 : Int)+1) * 277200069016651926710930898944000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5695984096319217176219591114751 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P01AtanValue.lo))) = N3.frac (-318557274573) 1099511627776 := root129_rdn_cert (-318557274573 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386000345083259633554654494720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-318557274569 : Int)-1) * 1386000345083259633554654494720000 < (-401560548636770152336180623311479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563920634542210660049088514359295 rfl
  have hInt84 : (-401560548636770152336180623311479 : Int) * 1099511627776 ≤ (-318557274569 : Int) * 1386000345083259633554654494720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822079710541048973505565980360704 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P01AtanValue.hi))) = N3.frac (-318557274569) 1099511627776 := root129_rup_cert (-318557274569 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P01.g.lo = N3.frac (-318557274573) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-318557274573 : Int) * 1099511627776 = (-318557274573 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P01AtanValue.lo))) = q11EdgeS002G039082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P01.g.hi = N3.frac (-318557274569) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-318557274569 : Int) * 1099511627776 = (-318557274569 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P01AtanValue.hi))) = q11EdgeS002G039082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P01.l.lo = N3.frac (1546988071757) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1546988071757 : Int) * 2199023255552 = (1546988071757 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.lo) = q11EdgeS002G039082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P01.l.hi = N3.frac (1546988071759) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1546988071759 : Int) * 2199023255552 = (1546988071759 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P01LogValue.hi) = q11EdgeS002G039082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P01.a.lo = N3.frac (1613342932751) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1613342932751 : Int) * 1099511627776 = (1613342932751 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G039082P01AtanValue.lo = q11EdgeS002G039082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P01.a.hi = N3.frac (1613342932753) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1613342932753 : Int) * 1099511627776 = (1613342932753 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G039082P01AtanValue.hi = q11EdgeS002G039082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P01_exact : edge (q11EdgeS002G039082X - pinnedEdge 1) q11EdgeS002G039082Y = q11EdgeS002G039082P01 := by
  rw [q11EdgeS002G039082P01U_exact]
  exact q11EdgeS002G039082P01AtU_exact

end Li2Lean.P0.Q11Data
end
