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
def q11EdgeS002G039082P08U : Rat := ((1430713929293753482031 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082P08LogArgument : Rat := ((2116164274155848631284921927803337039884961 : Rat) / 1589011439248831194964659397935774025000000)
def q11EdgeS002G039082P08AtanArgument : Rat := ((1430713929293753482031 : Rat) / 263100601825000000000)
theorem q11EdgeS002G039082P08U_exact : q11EdgeS002G039082X - pinnedEdge 8 = q11EdgeS002G039082P08U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (40 : Int) * 1260559970508674845000) * (1260559970508674845000 : Int) = (1430713929293753482031 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 8) = N3.frac (1430713929293753482031) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P08U = N3.frac (1430713929293753482031) (1260559970508674845000) := rfl
  have hInt9 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1430713929293753482031 : Int) * 1260559970508674845000 = (1430713929293753482031 : Int) * 1260559970508674845000 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 8) = q11EdgeS002G039082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P08LogArgument_exact : q11EdgeS002G039082P08U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P08LogArgument := by
  have hBridge1 : q11EdgeS002G039082P08U = N3.frac (1430713929293753482031) (1260559970508674845000) := rfl
  have hInt2 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1430713929293753482031 : Int) * (1430713929293753482031 : Int) * (1589011439248831194964659397935774025000000 : Int) = (2046942347475171437954296927803337039884961 : Int) * 1260559970508674845000 * 1260559970508674845000 := rfl
  have hBridge6 : (q11EdgeS002G039082P08U * q11EdgeS002G039082P08U) = N3.frac (2046942347475171437954296927803337039884961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08U ^ 2) = (q11EdgeS002G039082P08U * q11EdgeS002G039082P08U) := pow_two q11EdgeS002G039082P08U
  have hBridge8 : (q11EdgeS002G039082P08U ^ 2) = N3.frac (2046942347475171437954296927803337039884961) (1589011439248831194964659397935774025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2046942347475171437954296927803337039884961 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 1589011439248831194964659397935774025000000) * (1589011439248831194964659397935774025000000 : Int) = (2116164274155848631284921927803337039884961 : Int) * 1589011439248831194964659397935774025000000 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P08U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P08LogArgument = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := rfl
  have hInt23 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2116164274155848631284921927803337039884961 : Int) * 1589011439248831194964659397935774025000000 = (2116164274155848631284921927803337039884961 : Int) * 1589011439248831194964659397935774025000000 := rfl
  have hBridge26 : ((q11EdgeS002G039082P08U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P08AtanArgument_exact : q11EdgeS002G039082P08U / q11EdgeS002G039082Y = q11EdgeS002G039082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P08U = N3.frac (1430713929293753482031) (1260559970508674845000) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1430713929293753482031 : Int) * 252111994101734969 * (263100601825000000000 : Int) = (1430713929293753482031 : Int) * 1260559970508674845000 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P08U / q11EdgeS002G039082Y) = N3.frac (1430713929293753482031) (263100601825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P08AtanArgument = N3.frac (1430713929293753482031) (263100601825000000000) := rfl
  have hInt10 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1430713929293753482031 : Int) * 263100601825000000000 = (1430713929293753482031 : Int) * 263100601825000000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P08U / q11EdgeS002G039082Y) = q11EdgeS002G039082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P08LogK : Int := 0
def q11EdgeS002G039082P08LogDown : Rat := ((1464273427017 : Rat) / 1099511627776)
def q11EdgeS002G039082P08LogUp : Rat := ((732136713509 : Rat) / 549755813888)
def q11EdgeS002G039082P08LogY : Rat := ((364761799241 : Rat) / 2563785054793)
theorem q11EdgeS002G039082P08LogK_exact : logRed q11EdgeS002G039082P08LogArgument = q11EdgeS002G039082P08LogK := by
  have hBridge1 : q11EdgeS002G039082P08LogArgument = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := rfl
  have hInt2 : (1589011439248831194964659397935774025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-63581954177006603657731828239763372659359 : Int) * 2116164274155848631284921927803337039884961 + (84675199049543013700173081523504626237200 : Int) * 1589011439248831194964659397935774025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P08LogArgument.num = (2116164274155848631284921927803337039884961 : Int) ∧ q11EdgeS002G039082P08LogArgument.den = (1589011439248831194964659397935774025000000 : Nat) := N3.canonical hInt2 (-63581954177006603657731828239763372659359) (84675199049543013700173081523504626237200) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2116164274155848631284921927803337039884961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2116164274155848631284921927803337039884961 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2116164274155848631284921927803337039884961 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589011439248831194964659397935774025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589011439248831194964659397935774025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589011439248831194964659397935774025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2116164274155848631284921927803337039884961 : Int) * 1 * (1589011439248831194964659397935774025000000 : Int) = (2116164274155848631284921927803337039884961 : Int) * 1589011439248831194964659397935774025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P08LogArgument / pow2z (0 : Int)) = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2116164274155848631284921927803337039884961 : Int) * 3 ≤ (4 : Int) * 1589011439248831194964659397935774025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7552934527778886003871808333084980345117 rfl
  have hBridge42 : (q11EdgeS002G039082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt45 : (2 : Int) * 1589011439248831194964659397935774025000000 ≤ (2116164274155848631284921927803337039884961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3170469943969883503925446987538463069654883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G039082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2116164274155848631284921927803337039884961 : Int) - (Nat.log2 1589011439248831194964659397935774025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G039082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G039082P08LogDown_exact : rdn (q11EdgeS002G039082P08LogArgument / pow2z q11EdgeS002G039082P08LogK) = q11EdgeS002G039082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogArgument = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2116164274155848631284921927803337039884961 : Int) * 1 * (1589011439248831194964659397935774025000000 : Int) = (2116164274155848631284921927803337039884961 : Int) * 1589011439248831194964659397935774025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P08LogArgument / pow2z q11EdgeS002G039082P08LogK) = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1589011439248831194964659397935774025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464273427017 : Int) * 1589011439248831194964659397935774025000000 ≤ (2116164274155848631284921927803337039884961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413102832109056466551293479425071467276736 rfl
  have hInt18 : (2116164274155848631284921927803337039884961 : Int) * 1099511627776 < ((1464273427017 : Int)+1) * 1589011439248831194964659397935774025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1175908607139774728413365918510702557723263 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P08LogArgument / pow2z q11EdgeS002G039082P08LogK)) = N3.frac (1464273427017) 1099511627776 := root129_rdn_cert (1464273427017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P08LogDown = N3.frac (1464273427017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464273427017 : Int) * 1099511627776 = (1464273427017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P08LogArgument / pow2z q11EdgeS002G039082P08LogK)) = q11EdgeS002G039082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P08LogUp_exact : rup (q11EdgeS002G039082P08LogArgument / pow2z q11EdgeS002G039082P08LogK) = q11EdgeS002G039082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogArgument = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := rfl
  have hInt10 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1589011439248831194964659397935774025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2116164274155848631284921927803337039884961 : Int) * 1 * (1589011439248831194964659397935774025000000 : Int) = (2116164274155848631284921927803337039884961 : Int) * 1589011439248831194964659397935774025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P08LogArgument / pow2z q11EdgeS002G039082P08LogK) = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1589011439248831194964659397935774025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464273427018 : Int)-1) * 1589011439248831194964659397935774025000000 < (2116164274155848631284921927803337039884961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413102832109056466551293479425071467276735 rfl
  have hInt18 : (2116164274155848631284921927803337039884961 : Int) * 1099511627776 ≤ (1464273427018 : Int) * 1589011439248831194964659397935774025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1175908607139774728413365918510702557723264 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P08LogArgument / pow2z q11EdgeS002G039082P08LogK)) = N3.frac (1464273427018) 1099511627776 := root129_rup_cert (1464273427018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P08LogUp = N3.frac (732136713509) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464273427018 : Int) * 549755813888 = (732136713509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P08LogArgument / pow2z q11EdgeS002G039082P08LogK)) = q11EdgeS002G039082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P08LogY_exact : logCoordinate q11EdgeS002G039082P08LogDown = q11EdgeS002G039082P08LogY := by
  have hBridge1 : q11EdgeS002G039082P08LogDown = N3.frac (1464273427017) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1464273427017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (364761799241 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P08LogDown - (1 : Rat)) = N3.frac (364761799241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1464273427017 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2563785054793 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P08LogDown + (1 : Rat)) = N3.frac (2563785054793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364761799241 : Int) * 1099511627776 * (2563785054793 : Int) = (364761799241 : Int) * 1099511627776 * (2563785054793 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P08LogDown - (1 : Rat)) / (q11EdgeS002G039082P08LogDown + (1 : Rat))) = N3.frac (364761799241) (2563785054793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P08LogDown = ((q11EdgeS002G039082P08LogDown - (1 : Rat)) / (q11EdgeS002G039082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P08LogDown = N3.frac (364761799241) (2563785054793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt23 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364761799241 : Int) * 2563785054793 = (364761799241 : Int) * 2563785054793 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P08LogDown = q11EdgeS002G039082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P08LogH0 : Rat := ((6114735631910655259949451015650626977303229036893770699997494899294422296925391491873866445570278393416882646033006280364778356 : Rat) / 6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255)
def q11EdgeS002G039082P08LogH1 : Rat := ((311785726228740931527101196705322992111377354167168913895325573488249836750340597527935576548436620421 : Rat) / 923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495)
def q11EdgeS002G039082P08LogH2 : Rat := ((28527141959827660653504814945293068030398974977802119408853842801215185206176 : Rat) / 140570719664686290876432185348654779698002872369778159440458591560050440144255)
def q11EdgeS002G039082P08LogH3 : Rat := ((4345675703868694686929558255074716823204154367179855 : Rat) / 29940543579333563459209042238308854121791060045723093)
def q11EdgeS002G039082P08LogH4 : Rat := ((73500392410649190428586068 : Rat) / 650726386910814655215012051)
def q11EdgeS002G039082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P08LogP1 : Rat := ((133051170185531588176081 : Rat) / 6572993807179946012272849)
def q11EdgeS002G039082P08LogP2 : Rat := ((17702613887739289791993456340678919124260518561 : Rat) / 43204247589225921297559945509825186322930822576801)
def q11EdgeS002G039082P08LogP3 : Rat := ((2355353493106355231254004119539006310177066028518474462644721236739441 : Rat) / 283981251847851092679660980502332888278793681555107392809007255676869576049)
def q11EdgeS002G039082P08LogP4 : Rat := ((313382538458379972246067952655807401337491510303355785424175272631512922922507591048625510721 : Rat) / 1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601)
def q11EdgeS002G039082P08LogP5 : Rat := ((41695913457599811678741887912858699947813466074813889054962269533151455239891191935465012383700728930811183501264401 : Rat) / 12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249)
def q11EdgeS002G039082P08LogP6 : Rat := ((5547690077488309379877194181600268819530751189526717705168214827983428452126573276542959568810769147273553414753274086414318327484924992481 : Rat) / 80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401)
theorem q11EdgeS002G039082P08LogH6_exact : hsum (q11EdgeS002G039082P08LogY ^ 2) 6 0 = q11EdgeS002G039082P08LogH6 := by
  have hBridge1 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt2 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge6 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge8 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P08LogH5_exact : hsum (q11EdgeS002G039082P08LogY ^ 2) 5 1 = q11EdgeS002G039082P08LogH5 := by
  have hBridge1 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt2 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge6 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge8 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133051170185531588176081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6572993807179946012272849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH6)) = q11EdgeS002G039082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 5 0 q11EdgeS002G039082P08LogH6 q11EdgeS002G039082P08LogH5 q11EdgeS002G039082P08LogH6_exact hBridge32
theorem q11EdgeS002G039082P08LogH4_exact : hsum (q11EdgeS002G039082P08LogY ^ 2) 4 2 = q11EdgeS002G039082P08LogH4 := by
  have hBridge1 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt2 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge6 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge8 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogH4 = N3.frac (73500392410649190428586068) (650726386910814655215012051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72302931878979406135001339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133051170185531588176081 : Int) * (1 : Int) * (72302931878979406135001339 : Int) = (133051170185531588176081 : Int) * 6572993807179946012272849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH5) = N3.frac (133051170185531588176081) (72302931878979406135001339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72302931878979406135001339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650726386910814655215012051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72302931878979406135001339 + (133051170185531588176081 : Int) * 9) * (650726386910814655215012051 : Int) = (73500392410649190428586068 : Int) * 9 * 72302931878979406135001339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH5)) = N3.frac (73500392410649190428586068) (650726386910814655215012051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650726386910814655215012051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650726386910814655215012051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73500392410649190428586068 : Int) * 650726386910814655215012051 = (73500392410649190428586068 : Int) * 650726386910814655215012051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH5)) = q11EdgeS002G039082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 4 1 q11EdgeS002G039082P08LogH5 q11EdgeS002G039082P08LogH4 q11EdgeS002G039082P08LogH5_exact hBridge32
theorem q11EdgeS002G039082P08LogH3_exact : hsum (q11EdgeS002G039082P08LogY ^ 2) 3 3 = q11EdgeS002G039082P08LogH3 := by
  have hBridge1 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt2 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge6 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge8 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogH3 = N3.frac (4345675703868694686929558255074716823204154367179855) (29940543579333563459209042238308854121791060045723093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P08LogH4 = N3.frac (73500392410649190428586068) (650726386910814655215012051) := rfl
  have hInt19 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650726386910814655215012051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4277220511333366208458434605472693445970151435103299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133051170185531588176081 : Int) * (73500392410649190428586068 : Int) * (4277220511333366208458434605472693445970151435103299 : Int) = (9779313219332639781589092800289053890571847439508 : Int) * 6572993807179946012272849 * 650726386910814655215012051 := rfl
  have hBridge23 : ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH4) = N3.frac (9779313219332639781589092800289053890571847439508) (4277220511333366208458434605472693445970151435103299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4277220511333366208458434605472693445970151435103299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29940543579333563459209042238308854121791060045723093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4277220511333366208458434605472693445970151435103299 + (9779313219332639781589092800289053890571847439508 : Int) * 7) * (29940543579333563459209042238308854121791060045723093 : Int) = (4345675703868694686929558255074716823204154367179855 : Int) * 7 * 4277220511333366208458434605472693445970151435103299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH4)) = N3.frac (4345675703868694686929558255074716823204154367179855) (29940543579333563459209042238308854121791060045723093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29940543579333563459209042238308854121791060045723093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29940543579333563459209042238308854121791060045723093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4345675703868694686929558255074716823204154367179855 : Int) * 29940543579333563459209042238308854121791060045723093 = (4345675703868694686929558255074716823204154367179855 : Int) * 29940543579333563459209042238308854121791060045723093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH4)) = q11EdgeS002G039082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 3 2 q11EdgeS002G039082P08LogH4 q11EdgeS002G039082P08LogH3 q11EdgeS002G039082P08LogH4_exact hBridge32
theorem q11EdgeS002G039082P08LogH2_exact : hsum (q11EdgeS002G039082P08LogY ^ 2) 2 4 = q11EdgeS002G039082P08LogH2 := by
  have hBridge1 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt2 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge6 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge8 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogH2 = N3.frac (28527141959827660653504814945293068030398974977802119408853842801215185206176) (140570719664686290876432185348654779698002872369778159440458591560050440144255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P08LogH3 = N3.frac (4345675703868694686929558255074716823204154367179855) (29940543579333563459209042238308854121791060045723093) := rfl
  have hInt19 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29940543579333563459209042238308854121791060045723093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28114143932937258175286437069730955939600574473955631888091718312010088028851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133051170185531588176081 : Int) * (4345675703868694686929558255074716823204154367179855 : Int) * (28114143932937258175286437069730955939600574473955631888091718312010088028851 : Int) = (82599605378080495643675575112422418159680100769297504152424897841019435465 : Int) * 6572993807179946012272849 * 29940543579333563459209042238308854121791060045723093 := rfl
  have hBridge23 : ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH3) = N3.frac (82599605378080495643675575112422418159680100769297504152424897841019435465) (28114143932937258175286437069730955939600574473955631888091718312010088028851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28114143932937258175286437069730955939600574473955631888091718312010088028851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140570719664686290876432185348654779698002872369778159440458591560050440144255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28114143932937258175286437069730955939600574473955631888091718312010088028851 + (82599605378080495643675575112422418159680100769297504152424897841019435465 : Int) * 5) * (140570719664686290876432185348654779698002872369778159440458591560050440144255 : Int) = (28527141959827660653504814945293068030398974977802119408853842801215185206176 : Int) * 5 * 28114143932937258175286437069730955939600574473955631888091718312010088028851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH3)) = N3.frac (28527141959827660653504814945293068030398974977802119408853842801215185206176) (140570719664686290876432185348654779698002872369778159440458591560050440144255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140570719664686290876432185348654779698002872369778159440458591560050440144255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140570719664686290876432185348654779698002872369778159440458591560050440144255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28527141959827660653504814945293068030398974977802119408853842801215185206176 : Int) * 140570719664686290876432185348654779698002872369778159440458591560050440144255 = (28527141959827660653504814945293068030398974977802119408853842801215185206176 : Int) * 140570719664686290876432185348654779698002872369778159440458591560050440144255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH3)) = q11EdgeS002G039082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 2 3 q11EdgeS002G039082P08LogH3 q11EdgeS002G039082P08LogH2 q11EdgeS002G039082P08LogH3_exact hBridge32
theorem q11EdgeS002G039082P08LogH1_exact : hsum (q11EdgeS002G039082P08LogY ^ 2) 1 5 = q11EdgeS002G039082P08LogH1 := by
  have hBridge1 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt2 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge6 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge8 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogH1 = N3.frac (311785726228740931527101196705322992111377354167168913895325573488249836750340597527935576548436620421) (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P08LogH2 = N3.frac (28527141959827660653504814945293068030398974977802119408853842801215185206176) (140570719664686290876432185348654779698002872369778159440458591560050440144255) := rfl
  have hInt19 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140570719664686290876432185348654779698002872369778159440458591560050440144255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133051170185531588176081 : Int) * (28527141959827660653504814945293068030398974977802119408853842801215185206176 : Int) * (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 : Int) = (3795569619803849202243125999903009092310316545051398828892286020454407515890623161216711713776676256 : Int) * 6572993807179946012272849 * 140570719664686290876432185348654779698002872369778159440458591560050440144255 := rfl
  have hBridge23 : ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH2) = N3.frac (3795569619803849202243125999903009092310316545051398828892286020454407515890623161216711713776676256) (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 + (3795569619803849202243125999903009092310316545051398828892286020454407515890623161216711713776676256 : Int) * 3) * (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 : Int) = (311785726228740931527101196705322992111377354167168913895325573488249836750340597527935576548436620421 : Int) * 3 * 923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH2)) = N3.frac (311785726228740931527101196705322992111377354167168913895325573488249836750340597527935576548436620421) (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311785726228740931527101196705322992111377354167168913895325573488249836750340597527935576548436620421 : Int) * 923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 = (311785726228740931527101196705322992111377354167168913895325573488249836750340597527935576548436620421 : Int) * 923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH2)) = q11EdgeS002G039082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 1 4 q11EdgeS002G039082P08LogH2 q11EdgeS002G039082P08LogH1 q11EdgeS002G039082P08LogH2_exact hBridge32
theorem q11EdgeS002G039082P08LogH0_exact : hsum (q11EdgeS002G039082P08LogY ^ 2) 0 6 = q11EdgeS002G039082P08LogH0 := by
  have hBridge1 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt2 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge6 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge8 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P08LogH0 = N3.frac (6114735631910655259949451015650626977303229036893770699997494899294422296925391491873866445570278393416882646033006280364778356) (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P08LogH1 = N3.frac (311785726228740931527101196705322992111377354167168913895325573488249836750340597527935576548436620421) (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495) := rfl
  have hInt19 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133051170185531588176081 : Int) * (311785726228740931527101196705322992111377354167168913895325573488249836750340597527935576548436620421 : Int) * (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 : Int) = (41483455721879769524421799656948651353981975879851490741239027041876910985830328258006906249457538649903371928286627108350101 : Int) * 6572993807179946012272849 * 923970469826811246974574212116259949057201112866352545199299862403386287703349923100156594503979832495 := rfl
  have hBridge23 : ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH1) = N3.frac (41483455721879769524421799656948651353981975879851490741239027041876910985830328258006906249457538649903371928286627108350101) (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 + (41483455721879769524421799656948651353981975879851490741239027041876910985830328258006906249457538649903371928286627108350101 : Int) * 1) * (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 : Int) = (6114735631910655259949451015650626977303229036893770699997494899294422296925391491873866445570278393416882646033006280364778356 : Int) * 1 * 6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH1)) = N3.frac (6114735631910655259949451015650626977303229036893770699997494899294422296925391491873866445570278393416882646033006280364778356) (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6114735631910655259949451015650626977303229036893770699997494899294422296925391491873866445570278393416882646033006280364778356 : Int) * 6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 = (6114735631910655259949451015650626977303229036893770699997494899294422296925391491873866445570278393416882646033006280364778356 : Int) * 6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P08LogY ^ 2) * q11EdgeS002G039082P08LogH1)) = q11EdgeS002G039082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 0 5 q11EdgeS002G039082P08LogH1 q11EdgeS002G039082P08LogH0 q11EdgeS002G039082P08LogH1_exact hBridge32
theorem q11EdgeS002G039082P08LogP0_exact : (q11EdgeS002G039082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P08LogP0 := by
  have hBridge1 : q11EdgeS002G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P08LogP1_exact : (q11EdgeS002G039082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P08LogP1 := by
  have hBridge1 : q11EdgeS002G039082P08LogP1 = N3.frac (133051170185531588176081) (6572993807179946012272849) := rfl
  have hBridge2 : q11EdgeS002G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt4 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge8 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge10 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133051170185531588176081 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 1 * 6572993807179946012272849 := rfl
  have hBridge15 : (q11EdgeS002G039082P08LogP0 * (q11EdgeS002G039082P08LogY ^ 2)) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133051170185531588176081 : Int) * 6572993807179946012272849 = (133051170185531588176081 : Int) * 6572993807179946012272849 := rfl
  have hBridge19 : (q11EdgeS002G039082P08LogP0 * (q11EdgeS002G039082P08LogY ^ 2)) = q11EdgeS002G039082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 0 q11EdgeS002G039082P08LogP0 q11EdgeS002G039082P08LogP1 q11EdgeS002G039082P08LogP0_exact hBridge19
theorem q11EdgeS002G039082P08LogP2_exact : (q11EdgeS002G039082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P08LogP2 := by
  have hBridge1 : q11EdgeS002G039082P08LogP2 = N3.frac (17702613887739289791993456340678919124260518561) (43204247589225921297559945509825186322930822576801) := rfl
  have hBridge2 : q11EdgeS002G039082P08LogP1 = N3.frac (133051170185531588176081) (6572993807179946012272849) := rfl
  have hBridge3 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt4 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge8 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge10 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge9.trans hBridge8
  have hInt11 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43204247589225921297559945509825186322930822576801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133051170185531588176081 : Int) * (133051170185531588176081 : Int) * (43204247589225921297559945509825186322930822576801 : Int) = (17702613887739289791993456340678919124260518561 : Int) * 6572993807179946012272849 * 6572993807179946012272849 := rfl
  have hBridge15 : (q11EdgeS002G039082P08LogP1 * (q11EdgeS002G039082P08LogY ^ 2)) = N3.frac (17702613887739289791993456340678919124260518561) (43204247589225921297559945509825186322930822576801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43204247589225921297559945509825186322930822576801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43204247589225921297559945509825186322930822576801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17702613887739289791993456340678919124260518561 : Int) * 43204247589225921297559945509825186322930822576801 = (17702613887739289791993456340678919124260518561 : Int) * 43204247589225921297559945509825186322930822576801 := rfl
  have hBridge19 : (q11EdgeS002G039082P08LogP1 * (q11EdgeS002G039082P08LogY ^ 2)) = q11EdgeS002G039082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 1 q11EdgeS002G039082P08LogP1 q11EdgeS002G039082P08LogP2 q11EdgeS002G039082P08LogP1_exact hBridge19
theorem q11EdgeS002G039082P08LogP3_exact : (q11EdgeS002G039082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P08LogP3 := by
  have hBridge1 : q11EdgeS002G039082P08LogP3 = N3.frac (2355353493106355231254004119539006310177066028518474462644721236739441) (283981251847851092679660980502332888278793681555107392809007255676869576049) := rfl
  have hBridge2 : q11EdgeS002G039082P08LogP2 = N3.frac (17702613887739289791993456340678919124260518561) (43204247589225921297559945509825186322930822576801) := rfl
  have hBridge3 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt4 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge8 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge10 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge9.trans hBridge8
  have hInt11 : (43204247589225921297559945509825186322930822576801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283981251847851092679660980502332888278793681555107392809007255676869576049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17702613887739289791993456340678919124260518561 : Int) * (133051170185531588176081 : Int) * (283981251847851092679660980502332888278793681555107392809007255676869576049 : Int) = (2355353493106355231254004119539006310177066028518474462644721236739441 : Int) * 43204247589225921297559945509825186322930822576801 * 6572993807179946012272849 := rfl
  have hBridge15 : (q11EdgeS002G039082P08LogP2 * (q11EdgeS002G039082P08LogY ^ 2)) = N3.frac (2355353493106355231254004119539006310177066028518474462644721236739441) (283981251847851092679660980502332888278793681555107392809007255676869576049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283981251847851092679660980502332888278793681555107392809007255676869576049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283981251847851092679660980502332888278793681555107392809007255676869576049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2355353493106355231254004119539006310177066028518474462644721236739441 : Int) * 283981251847851092679660980502332888278793681555107392809007255676869576049 = (2355353493106355231254004119539006310177066028518474462644721236739441 : Int) * 283981251847851092679660980502332888278793681555107392809007255676869576049 := rfl
  have hBridge19 : (q11EdgeS002G039082P08LogP2 * (q11EdgeS002G039082P08LogY ^ 2)) = q11EdgeS002G039082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 2 q11EdgeS002G039082P08LogP2 q11EdgeS002G039082P08LogP3 q11EdgeS002G039082P08LogP2_exact hBridge19
theorem q11EdgeS002G039082P08LogP4_exact : (q11EdgeS002G039082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P08LogP4 := by
  have hBridge1 : q11EdgeS002G039082P08LogP4 = N3.frac (313382538458379972246067952655807401337491510303355785424175272631512922922507591048625510721) (1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601) := rfl
  have hBridge2 : q11EdgeS002G039082P08LogP3 = N3.frac (2355353493106355231254004119539006310177066028518474462644721236739441) (283981251847851092679660980502332888278793681555107392809007255676869576049) := rfl
  have hBridge3 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt4 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge8 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge10 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge9.trans hBridge8
  have hInt11 : (283981251847851092679660980502332888278793681555107392809007255676869576049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2355353493106355231254004119539006310177066028518474462644721236739441 : Int) * (133051170185531588176081 : Int) * (1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601 : Int) = (313382538458379972246067952655807401337491510303355785424175272631512922922507591048625510721 : Int) * 283981251847851092679660980502332888278793681555107392809007255676869576049 * 6572993807179946012272849 := rfl
  have hBridge15 : (q11EdgeS002G039082P08LogP3 * (q11EdgeS002G039082P08LogY ^ 2)) = N3.frac (313382538458379972246067952655807401337491510303355785424175272631512922922507591048625510721) (1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313382538458379972246067952655807401337491510303355785424175272631512922922507591048625510721 : Int) * 1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601 = (313382538458379972246067952655807401337491510303355785424175272631512922922507591048625510721 : Int) * 1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601 := rfl
  have hBridge19 : (q11EdgeS002G039082P08LogP3 * (q11EdgeS002G039082P08LogY ^ 2)) = q11EdgeS002G039082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 3 q11EdgeS002G039082P08LogP3 q11EdgeS002G039082P08LogP4 q11EdgeS002G039082P08LogP3_exact hBridge19
theorem q11EdgeS002G039082P08LogP5_exact : (q11EdgeS002G039082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P08LogP5 := by
  have hBridge1 : q11EdgeS002G039082P08LogP5 = N3.frac (41695913457599811678741887912858699947813466074813889054962269533151455239891191935465012383700728930811183501264401) (12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249) := rfl
  have hBridge2 : q11EdgeS002G039082P08LogP4 = N3.frac (313382538458379972246067952655807401337491510303355785424175272631512922922507591048625510721) (1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601) := rfl
  have hBridge3 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt4 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge8 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge10 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge9.trans hBridge8
  have hInt11 : (1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313382538458379972246067952655807401337491510303355785424175272631512922922507591048625510721 : Int) * (133051170185531588176081 : Int) * (12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249 : Int) = (41695913457599811678741887912858699947813466074813889054962269533151455239891191935465012383700728930811183501264401 : Int) * 1866607009751133832271867095184363533448891137103742515554141136168457146875454390101326453543393601 * 6572993807179946012272849 := rfl
  have hBridge15 : (q11EdgeS002G039082P08LogP4 * (q11EdgeS002G039082P08LogY ^ 2)) = N3.frac (41695913457599811678741887912858699947813466074813889054962269533151455239891191935465012383700728930811183501264401) (12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41695913457599811678741887912858699947813466074813889054962269533151455239891191935465012383700728930811183501264401 : Int) * 12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249 = (41695913457599811678741887912858699947813466074813889054962269533151455239891191935465012383700728930811183501264401 : Int) * 12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249 := rfl
  have hBridge19 : (q11EdgeS002G039082P08LogP4 * (q11EdgeS002G039082P08LogY ^ 2)) = q11EdgeS002G039082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 4 q11EdgeS002G039082P08LogP4 q11EdgeS002G039082P08LogP5 q11EdgeS002G039082P08LogP4_exact hBridge19
theorem q11EdgeS002G039082P08LogP6_exact : (q11EdgeS002G039082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P08LogP6 := by
  have hBridge1 : q11EdgeS002G039082P08LogP6 = N3.frac (5547690077488309379877194181600268819530751189526717705168214827983428452126573276542959568810769147273553414753274086414318327484924992481) (80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401) := rfl
  have hBridge2 : q11EdgeS002G039082P08LogP5 = N3.frac (41695913457599811678741887912858699947813466074813889054962269533151455239891191935465012383700728930811183501264401) (12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249) := rfl
  have hBridge3 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hInt4 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge8 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge10 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge9.trans hBridge8
  have hInt11 : (12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41695913457599811678741887912858699947813466074813889054962269533151455239891191935465012383700728930811183501264401 : Int) * (133051170185531588176081 : Int) * (80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401 : Int) = (5547690077488309379877194181600268819530751189526717705168214827983428452126573276542959568810769147273553414753274086414318327484924992481 : Int) * 12269196315532879778636422658573087527170196082856402442941931055055647244322345785082544523880446171246422775969130612639249 * 6572993807179946012272849 := rfl
  have hBridge15 : (q11EdgeS002G039082P08LogP5 * (q11EdgeS002G039082P08LogY ^ 2)) = N3.frac (5547690077488309379877194181600268819530751189526717705168214827983428452126573276542959568810769147273553414753274086414318327484924992481) (80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5547690077488309379877194181600268819530751189526717705168214827983428452126573276542959568810769147273553414753274086414318327484924992481 : Int) * 80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401 = (5547690077488309379877194181600268819530751189526717705168214827983428452126573276542959568810769147273553414753274086414318327484924992481 : Int) * 80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401 := rfl
  have hBridge19 : (q11EdgeS002G039082P08LogP5 * (q11EdgeS002G039082P08LogY ^ 2)) = q11EdgeS002G039082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08LogY ^ 2) 5 q11EdgeS002G039082P08LogP5 q11EdgeS002G039082P08LogP6 q11EdgeS002G039082P08LogP5_exact hBridge19
def q11EdgeS002G039082P08LogPositive : QI := ⟨((315002449315 : Rat) / 1099511627776), ((19687653085 : Rat) / 68719476736)⟩
theorem q11EdgeS002G039082P08LogPositive_exact : logPos q11EdgeS002G039082P08LogArgument q11EdgeS002G039082P08LogK = q11EdgeS002G039082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P08LogArgument q11EdgeS002G039082P08LogK q11EdgeS002G039082P08LogDown q11EdgeS002G039082P08LogUp q11EdgeS002G039082P08LogY q11EdgeS002G039082P08LogH0 q11EdgeS002G039082P08LogP6 q11EdgeS002G039082P08LogPositive
    q11EdgeS002G039082P08LogDown_exact q11EdgeS002G039082P08LogUp_exact q11EdgeS002G039082P08LogY_exact q11EdgeS002G039082P08LogH0_exact q11EdgeS002G039082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P08LogDown = N3.frac (1464273427017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P08LogUp = N3.frac (732136713509) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G039082P08LogY = N3.frac (364761799241) (2563785054793) := rfl
  have hBridge7 : q11EdgeS002G039082P08LogH0 = N3.frac (6114735631910655259949451015650626977303229036893770699997494899294422296925391491873866445570278393416882646033006280364778356) (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255) := rfl
  have hBridge8 : q11EdgeS002G039082P08LogP6 = N3.frac (5547690077488309379877194181600268819530751189526717705168214827983428452126573276542959568810769147273553414753274086414318327484924992481) (80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1464273427017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464273427016 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2563785054793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2563785054792 rfl
  have hInt15 : (0 : Int) * 2563785054793 ≤ (364761799241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364761799241 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G039082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364761799241 : Int) * (6114735631910655259949451015650626977303229036893770699997494899294422296925391491873866445570278393416882646033006280364778356 : Int) * (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 : Int) = (2230421970978783707178442319178917546490859093536487370315974273659353578422173742914224755313552141096008963752348301898109442938734027796 : Int) * 2563785054793 * 6073252176188775490425029215993678325949247061013919209256255872252545385939561163615859539320820854766979274104719653256428255 := rfl
  have hBridge21 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0) = N3.frac (2230421970978783707178442319178917546490859093536487370315974273659353578422173742914224755313552141096008963752348301898109442938734027796) (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2230421970978783707178442319178917546490859093536487370315974273659353578422173742914224755313552141096008963752348301898109442938734027796 : Int) * (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 : Int) = (4460843941957567414356884638357835092981718187072974740631948547318707156844347485828449510627104282192017927504696603796218885877468055592 : Int) * 1 * 15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) = N3.frac (4460843941957567414356884638357835092981718187072974740631948547318707156844347485828449510627104282192017927504696603796218885877468055592) (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206757346660599731102163926345288017600517570817941512180218057253438802461049880880777613936462223889323734523534990567053483877985960897976675216490152705821993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364761799241 : Int) * (5547690077488309379877194181600268819530751189526717705168214827983428452126573276542959568810769147273553414753274086414318327484924992481 : Int) * (206757346660599731102163926345288017600517570817941512180218057253438802461049880880777613936462223889323734523534990567053483877985960897976675216490152705821993 : Int) = (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921 : Int) * 2563785054793 * 80645351401072629640625610355973277543036477084601018916825875704787489968397873863195592200744656994998310621441562645231929298982893970752994450401 := rfl
  have hBridge31 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) = N3.frac (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921) (206757346660599731102163926345288017600517570817941512180218057253438802461049880880777613936462223889323734523534990567053483877985960897976675216490152705821993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2563785054793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (364761799241 : Int) * (364761799241 : Int) * (6572993807179946012272849 : Int) = (133051170185531588176081 : Int) * 2563785054793 * 2563785054793 := rfl
  have hBridge36 : (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) = N3.frac (133051170185531588176081) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G039082P08LogY ^ 2) = (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogY) := pow_two q11EdgeS002G039082P08LogY
  have hBridge38 : (q11EdgeS002G039082P08LogY ^ 2) = N3.frac (133051170185531588176081) (6572993807179946012272849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6572993807179946012272849 - (133051170185531588176081 : Int) * 1) * (6572993807179946012272849 : Int) = (6439942636994414424096768 : Int) * 1 * 6572993807179946012272849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2)) = N3.frac (6439942636994414424096768) (6572993807179946012272849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (206757346660599731102163926345288017600517570817941512180218057253438802461049880880777613936462223889323734523534990567053483877985960897976675216490152705821993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6572993807179946012272849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202572144646929965962687090454959655187273974929385166134471245460803355947914794052067174390865117866064805592725114284151263354490037108672351354933439392382976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6439942636994414424096768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921 : Int) * 6572993807179946012272849 * (202572144646929965962687090454959655187273974929385166134471245460803355947914794052067174390865117866064805592725114284151263354490037108672351354933439392382976 : Int) = (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921 : Int) * 206757346660599731102163926345288017600517570817941512180218057253438802461049880880777613936462223889323734523534990567053483877985960897976675216490152705821993 * (6439942636994414424096768 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))) = N3.frac (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921) (202572144646929965962687090454959655187273974929385166134471245460803355947914794052067174390865117866064805592725114284151263354490037108672351354933439392382976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (202572144646929965962687090454959655187273974929385166134471245460803355947914794052067174390865117866064805592725114284151263354490037108672351354933439392382976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921 : Int) * (101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488 : Int) = (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921 : Int) * 1 * 202572144646929965962687090454959655187273974929385166134471245460803355947914794052067174390865117866064805592725114284151263354490037108672351354933439392382976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2)))) = N3.frac (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921) (101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G039082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G039082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G039082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((732136713509 : Int) * 1099511627776 - (1464273427017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G039082P08LogUp - q11EdgeS002G039082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464273427017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1464273427017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1464273427017 : Int) = (1 : Int) * 1099511627776 * (1464273427017 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G039082P08LogUp - q11EdgeS002G039082P08LogDown) / q11EdgeS002G039082P08LogDown) = N3.frac (1) (1464273427017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4460843941957567414356884638357835092981718187072974740631948547318707156844347485828449510627104282192017927504696603796218885877468055592 : Int) * 101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488 - (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921 : Int) * 15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215) * (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) = (4787929849464570948989225504484415700896552529713031991564168746985047618495705956210139701030140226285917435368949769056494791326787717670685298200804085144945811 : Int) * 15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 * 101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) = N3.frac (4787929849464570948989225504484415700896552529713031991564168746985047618495705956210139701030140226285917435368949769056494791326787717670685298200804085144945811) (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G039082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4787929849464570948989225504484415700896552529713031991564168746985047618495705956210139701030140226285917435368949769056494791326787717670685298200804085144945811 : Int) * 1 + (0 : Int) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520) * (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) = (4787929849464570948989225504484415700896552529713031991564168746985047618495705956210139701030140226285917435368949769056494791326787717670685298200804085144945811 : Int) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) + ((q11EdgeS002G039082P08LogK : Rat) * L2.lo)) = N3.frac (4787929849464570948989225504484415700896552529713031991564168746985047618495705956210139701030140226285917435368949769056494791326787717670685298200804085144945811) (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4460843941957567414356884638357835092981718187072974740631948547318707156844347485828449510627104282192017927504696603796218885877468055592 : Int) * 101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488 + (2023585414296078439547262309303250551261307925220066545378248605219250677929480501019638592750533700816592653180923769856107267317923102561297956506921 : Int) * 15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215) * (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) = (4787929850132354135706931389535012262966625211629263606886790706959869658218058679926868266366620961893593556638425344606199635379303115885599922046032410792229741 : Int) * 15570513163301846260630908975384978418835406890058665074038725194221020080624777149647261287021422433144497053507664042243935874624648376215 * 101286072323464982981343545227479827593636987464692583067235622730401677973957397026033587195432558933032402796362557142075631677245018554336175677466719696191488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) = N3.frac (4787929850132354135706931389535012262966625211629263606886790706959869658218058679926868266366620961893593556638425344606199635379303115885599922046032410792229741) (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464273427017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4787929850132354135706931389535012262966625211629263606886790706959869658218058679926868266366620961893593556638425344606199635379303115885599922046032410792229741 : Int) * 1464273427017 + (1 : Int) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520) * (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) = (4787929850143767442555924488127580522614801228920965172838731832764996270415897276951643554021878235094869098586458430265879000353689098526382261638794937386728301 : Int) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 * 1464273427017 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) + ((q11EdgeS002G039082P08LogUp - q11EdgeS002G039082P08LogDown) / q11EdgeS002G039082P08LogDown)) = N3.frac (4787929850143767442555924488127580522614801228920965172838731832764996270415897276951643554021878235094869098586458430265879000353689098526382261638794937386728301) (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G039082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4787929850143767442555924488127580522614801228920965172838731832764996270415897276951643554021878235094869098586458430265879000353689098526382261638794937386728301 : Int) * 1 + (0 : Int) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520) * (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Int) = (4787929850143767442555924488127580522614801228920965172838731832764996270415897276951643554021878235094869098586458430265879000353689098526382261638794937386728301 : Int) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) + ((q11EdgeS002G039082P08LogUp - q11EdgeS002G039082P08LogDown) / q11EdgeS002G039082P08LogDown)) + ((q11EdgeS002G039082P08LogK : Rat) * L2.hi)) = N3.frac (4787929850143767442555924488127580522614801228920965172838731832764996270415897276951643554021878235094869098586458430265879000353689098526382261638794937386728301) (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315002449315 : Int) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 ≤ (4787929849464570948989225504484415700896552529713031991564168746985047618495705956210139701030140226285917435368949769056494791326787717670685298200804085144945811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3118119349513126461126646353340777072707312505685059115066280873978870679560608903226652848623221864266224738658244200764714869544012210693947584476089004941377536 rfl
  have hInt114 : (4787929849464570948989225504484415700896552529713031991564168746985047618495705956210139701030140226285917435368949769056494791326787717670685298200804085144945811 : Int) * 1099511627776 < ((315002449315 : Int)+1) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13594082583858595730795038609193394480242790425989217091027596876537406186142361606068889038623150359684121722741577727677764357201415850771521402305919744930217983 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) + ((q11EdgeS002G039082P08LogK : Rat) * L2.lo))) = N3.frac (315002449315) 1099511627776 := root129_rdn_cert (315002449315 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315002449360 : Int)-1) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 < (4787929850143767442555924488127580522614801228920965172838731832764996270415897276951643554021878235094869098586458430265879000353689098526382261638794937386728301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14565676502430061549073459865529693253011997547853846876048520665729075698468119219344475354642314234836474066774619783054199130814669538898991353427468310225616895 rfl
  have hInt118 : (4787929850143767442555924488127580522614801228920965172838731832764996270415897276951643554021878235094869098586458430265879000353689098526382261638794937386728301 : Int) * 1099511627776 ≤ (315002449360 : Int) * 16712201933371722191921684962534171552950102931674276206093877750516276865702970509295541887246372223950346461399821928442479226745428061465468986782008749871595520 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2146525430941660642848225097004478299938105383820429330045357084787201167234851289951066532604057989113872394625202145388280095930758522566477633354540439645978624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) + ((q11EdgeS002G039082P08LogUp - q11EdgeS002G039082P08LogDown) / q11EdgeS002G039082P08LogDown)) + ((q11EdgeS002G039082P08LogK : Rat) * L2.hi))) = N3.frac (315002449360) 1099511627776 := root129_rup_cert (315002449360 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G039082P08LogPositive.lo = N3.frac (315002449315) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G039082P08LogPositive.hi = N3.frac (19687653085) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315002449315 : Int) * 1099511627776 = (315002449315 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) + ((q11EdgeS002G039082P08LogK : Rat) * L2.lo))) = q11EdgeS002G039082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315002449360 : Int) * 68719476736 = (19687653085 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G039082P08LogY * q11EdgeS002G039082P08LogP6) / ((1 : Rat) - (q11EdgeS002G039082P08LogY ^ 2))))) + ((q11EdgeS002G039082P08LogUp - q11EdgeS002G039082P08LogDown) / q11EdgeS002G039082P08LogDown)) + ((q11EdgeS002G039082P08LogK : Rat) * L2.hi))) = q11EdgeS002G039082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G039082P08LogValue : QI := ⟨((315002449315 : Rat) / 1099511627776), ((19687653085 : Rat) / 68719476736)⟩
theorem q11EdgeS002G039082P08LogValue_exact : logI q11EdgeS002G039082P08LogArgument = q11EdgeS002G039082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P08LogArgument q11EdgeS002G039082P08LogK q11EdgeS002G039082P08LogPositive q11EdgeS002G039082P08LogValue q11EdgeS002G039082P08LogK_exact q11EdgeS002G039082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P08LogArgument = N3.frac (2116164274155848631284921927803337039884961) (1589011439248831194964659397935774025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589011439248831194964659397935774025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589011439248831194964659397935774024999999 rfl
  have hInt7 : (0 : Int) * 1589011439248831194964659397935774025000000 < (2116164274155848631284921927803337039884961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2116164274155848631284921927803337039884960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P08LogPositive.lo = N3.frac (315002449315) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G039082P08LogPositive.hi = N3.frac (19687653085) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G039082P08LogValue.lo = N3.frac (315002449315) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G039082P08LogValue.hi = N3.frac (19687653085) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315002449315 : Int) * 1099511627776 = (315002449315 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G039082P08LogPositive.lo = q11EdgeS002G039082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19687653085 : Int) * 68719476736 = (19687653085 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G039082P08LogPositive.hi = q11EdgeS002G039082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P08AtanMagnitude : Rat := ((1430713929293753482031 : Rat) / 263100601825000000000)
def q11EdgeS002G039082P08AtanReduced : Rat := ((263100601825000000000 : Rat) / 1430713929293753482031)
def q11EdgeS002G039082P08AtanRatio : Rat := ((-378311521993753482031 : Rat) / 5985956319000013928124)
def q11EdgeS002G039082P08AtanDown : Rat := ((-17372241593 : Rat) / 274877906944)
def q11EdgeS002G039082P08AtanUp : Rat := ((-69488966371 : Rat) / 1099511627776)
def q11EdgeS002G039082P08AtanIndex : Nat := 1
theorem q11EdgeS002G039082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P08AtanArgument = q11EdgeS002G039082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P08AtanArgument = N3.frac (1430713929293753482031) (263100601825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (0 : Int) * 263100601825000000000 ≤ (1430713929293753482031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430713929293753482031 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P08AtanMagnitude = N3.frac (1430713929293753482031) (263100601825000000000) := rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1430713929293753482031 : Int) * 263100601825000000000 = (1430713929293753482031 : Int) * 263100601825000000000 := rfl
  have hBridge11 : q11EdgeS002G039082P08AtanArgument = q11EdgeS002G039082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P08AtanMagnitude = q11EdgeS002G039082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P08AtanMagnitude = N3.frac (1430713929293753482031) (263100601825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt5 : (1 : Int) * 263100601825000000000 < (1430713929293753482031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1167613327468753482030 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263100601825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263100601825000000000 * (1430713929293753482031 : Int) = (263100601825000000000 : Int) * 1 * (1430713929293753482031 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P08AtanMagnitude) = N3.frac (263100601825000000000) (1430713929293753482031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P08AtanReduced = N3.frac (263100601825000000000) (1430713929293753482031) := rfl
  have hInt14 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263100601825000000000 : Int) * 1430713929293753482031 = (263100601825000000000 : Int) * 1430713929293753482031 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P08AtanMagnitude) = q11EdgeS002G039082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P08AtanIndex_exact : atIdx q11EdgeS002G039082P08AtanReduced = q11EdgeS002G039082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P08AtanReduced = N3.frac (263100601825000000000) (1430713929293753482031) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1430713929293753482031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1430713929293753482030 rfl
  have hInt12 : (1 : Int) * 1430713929293753482031 ≤ (263100601825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 674090885306246517969 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G039082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1430713929293753482031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1430713929293753482030 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (263100601825000000000 : Int) * 8 < (3 : Int) * 1430713929293753482031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187336973281260446092 rfl
  have hBridge25 : q11EdgeS002G039082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G039082P08AtanIndex]
theorem q11EdgeS002G039082P08AtanRatio_exact : (q11EdgeS002G039082P08AtanReduced - (q11EdgeS002G039082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P08AtanReduced * ((q11EdgeS002G039082P08AtanIndex : Rat) / 4)) = q11EdgeS002G039082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P08AtanReduced = N3.frac (263100601825000000000) (1430713929293753482031) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G039082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G039082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G039082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5722855717175013928124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263100601825000000000 : Int) * 4 - (1 : Int) * 1430713929293753482031) * (5722855717175013928124 : Int) = (-378311521993753482031 : Int) * 1430713929293753482031 * 4 := rfl
  have hBridge16 : (q11EdgeS002G039082P08AtanReduced - ((q11EdgeS002G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-378311521993753482031) (5722855717175013928124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263100601825000000000 : Int) * (1 : Int) * (1430713929293753482031 : Int) = (65775150456250000000 : Int) * 1430713929293753482031 * 4 := rfl
  have hBridge22 : (q11EdgeS002G039082P08AtanReduced * ((q11EdgeS002G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (65775150456250000000) (1430713929293753482031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1430713929293753482031 + (65775150456250000000 : Int) * 1) * (1430713929293753482031 : Int) = (1496489079750003482031 : Int) * 1 * 1430713929293753482031 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P08AtanReduced * ((q11EdgeS002G039082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1496489079750003482031) (1430713929293753482031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5722855717175013928124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1430713929293753482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5985956319000013928124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1496489079750003482031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-378311521993753482031 : Int) * 1430713929293753482031 * (5985956319000013928124 : Int) = (-378311521993753482031 : Int) * 5722855717175013928124 * (1496489079750003482031 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P08AtanReduced - ((q11EdgeS002G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P08AtanReduced * ((q11EdgeS002G039082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-378311521993753482031) (5985956319000013928124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P08AtanRatio = N3.frac (-378311521993753482031) (5985956319000013928124) := rfl
  have hInt35 : (5985956319000013928124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5985956319000013928124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-378311521993753482031 : Int) * 5985956319000013928124 = (-378311521993753482031 : Int) * 5985956319000013928124 := rfl
  have hBridge38 : ((q11EdgeS002G039082P08AtanReduced - ((q11EdgeS002G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P08AtanReduced * ((q11EdgeS002G039082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P08AtanDown_exact : rdn q11EdgeS002G039082P08AtanRatio = q11EdgeS002G039082P08AtanDown := by
  have hBridge1 : q11EdgeS002G039082P08AtanRatio = N3.frac (-378311521993753482031) (5985956319000013928124) := rfl
  have hInt2 : 0 < (5985956319000013928124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-69488966372 : Int) * 5985956319000013928124 ≤ (-378311521993753482031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1484956586967484553072 rfl
  have hInt4 : (-378311521993753482031 : Int) * 1099511627776 < ((-69488966372 : Int)+1) * 5985956319000013928124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4500999732032529375051 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P08AtanRatio) = N3.frac (-69488966372) 1099511627776 := root129_rdn_cert (-69488966372 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69488966372 : Int) * 274877906944 = (-17372241593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P08AtanRatio) = q11EdgeS002G039082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P08AtanUp_exact : rup q11EdgeS002G039082P08AtanRatio = q11EdgeS002G039082P08AtanUp := by
  have hBridge1 : q11EdgeS002G039082P08AtanRatio = N3.frac (-378311521993753482031) (5985956319000013928124) := rfl
  have hInt2 : 0 < (5985956319000013928124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-69488966371 : Int)-1) * 5985956319000013928124 < (-378311521993753482031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1484956586967484553071 rfl
  have hInt4 : (-378311521993753482031 : Int) * 1099511627776 ≤ (-69488966371 : Int) * 5985956319000013928124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4500999732032529375052 rfl
  have hBridge5 : (rup q11EdgeS002G039082P08AtanRatio) = N3.frac (-69488966371) 1099511627776 := root129_rup_cert (-69488966371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P08AtanUp = N3.frac (-69488966371) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69488966371 : Int) * 1099511627776 = (-69488966371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P08AtanRatio) = q11EdgeS002G039082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P08AtanH0 : Rat := ((1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339 : Rat) / (495 * 2 ^ 380))
def q11EdgeS002G039082P08AtanH1 : Rat := ((5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069 : Rat) / (495 * 2 ^ 304))
def q11EdgeS002G039082P08AtanH2 : Rat := ((42583096057609954092934828907625913712930046435293841272840641407851779 : Rat) / (495 * 2 ^ 228))
def q11EdgeS002G039082P08AtanH3 : Rat := ((563439995766687571196016072159258626720984169439 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G039082P08AtanH4 : Rat := ((828420347983367525011655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G039082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P08AtanP1 : Rat := ((301794777965559177649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G039082P08AtanP2 : Rat := ((91080088007281163330071204088213141167201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G039082P08AtanP3 : Rat := ((27487494937241007940008363621235379439055272948414745571090449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G039082P08AtanP4 : Rat := ((8295582431414081993743531968679998906622271874779652904667557034592531804638174401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G039082P08AtanP5 : Rat := ((2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G039082P08AtanP6 : Rat := ((755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G039082P08AtanH6_exact : hsum (-q11EdgeS002G039082P08AtanDown ^ 2) 6 0 = q11EdgeS002G039082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge8 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (-301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P08AtanH5_exact : hsum (-q11EdgeS002G039082P08AtanDown ^ 2) 5 1 = q11EdgeS002G039082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge8 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (-301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-301794777965559177649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH6)) = q11EdgeS002G039082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P08AtanDown ^ 2) 5 0 q11EdgeS002G039082P08AtanH6 q11EdgeS002G039082P08AtanH5 q11EdgeS002G039082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8cc596dec3af922c : q11EdgeS002G039082P08AtanH4 = N3.frac (828420347983367525011655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanH4_exact : hsum (-q11EdgeS002G039082P08AtanDown ^ 2) 4 2 = q11EdgeS002G039082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge8 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (-301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P08AtanH4 = N3.frac (828420347983367525011655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8cc596dec3af922c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-301794777965559177649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-301794777965559177649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH5) = N3.frac (-301794777965559177649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-301794777965559177649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828420347983367525011655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH5)) = N3.frac (828420347983367525011655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828420347983367525011655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828420347983367525011655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH5)) = q11EdgeS002G039082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P08AtanDown ^ 2) 4 1 q11EdgeS002G039082P08AtanH5 q11EdgeS002G039082P08AtanH4 q11EdgeS002G039082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4ca84e114d6d62b : q11EdgeS002G039082P08AtanH3 = N3.frac (563439995766687571196016072159258626720984169439) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanH3_exact : hsum (-q11EdgeS002G039082P08AtanDown ^ 2) 3 3 = q11EdgeS002G039082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge8 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (-301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P08AtanH3 = N3.frac (563439995766687571196016072159258626720984169439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c4ca84e114d6d62b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P08AtanH4 = N3.frac (828420347983367525011655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8cc596dec3af922c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-301794777965559177649 : Int) * (828420347983367525011655 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-250012934981791671866453106105921040940499095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH4) = N3.frac (-250012934981791671866453106105921040940499095) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-250012934981791671866453106105921040940499095 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563439995766687571196016072159258626720984169439 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH4)) = N3.frac (563439995766687571196016072159258626720984169439) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563439995766687571196016072159258626720984169439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563439995766687571196016072159258626720984169439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH4)) = q11EdgeS002G039082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P08AtanDown ^ 2) 3 2 q11EdgeS002G039082P08AtanH4 q11EdgeS002G039082P08AtanH3 q11EdgeS002G039082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_94162ba5e6289393 : q11EdgeS002G039082P08AtanH2 = N3.frac (42583096057609954092934828907625913712930046435293841272840641407851779) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanH2_exact : hsum (-q11EdgeS002G039082P08AtanDown ^ 2) 2 4 = q11EdgeS002G039082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge8 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (-301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P08AtanH2 = N3.frac (42583096057609954092934828907625913712930046435293841272840641407851779) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_94162ba5e6289393
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P08AtanH3 = N3.frac (563439995766687571196016072159258626720984169439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c4ca84e114d6d62b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-301794777965559177649 : Int) * (563439995766687571196016072159258626720984169439 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-24291892631331868363544598042636254822238066002085107445495445381273 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH3) = N3.frac (-24291892631331868363544598042636254822238066002085107445495445381273) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-24291892631331868363544598042636254822238066002085107445495445381273 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42583096057609954092934828907625913712930046435293841272840641407851779 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH3)) = N3.frac (42583096057609954092934828907625913712930046435293841272840641407851779) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42583096057609954092934828907625913712930046435293841272840641407851779 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42583096057609954092934828907625913712930046435293841272840641407851779 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH3)) = q11EdgeS002G039082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P08AtanDown ^ 2) 2 3 q11EdgeS002G039082P08AtanH3 q11EdgeS002G039082P08AtanH2 q11EdgeS002G039082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14cf72ebf0008187 : q11EdgeS002G039082P08AtanH1 = N3.frac (5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanH1_exact : hsum (-q11EdgeS002G039082P08AtanDown ^ 2) 1 5 = q11EdgeS002G039082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge8 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (-301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P08AtanH1 = N3.frac (5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_14cf72ebf0008187
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P08AtanH2 = N3.frac (42583096057609954092934828907625913712930046435293841272840641407851779) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_94162ba5e6289393
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-301794777965559177649 : Int) * (42583096057609954092934828907625913712930046435293841272840641407851779 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-12851356019792474459591745168080911349412755610118117650736042799297938848349344342921687571 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH2) = N3.frac (-12851356019792474459591745168080911349412755610118117650736042799297938848349344342921687571) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-12851356019792474459591745168080911349412755610118117650736042799297938848349344342921687571 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH2)) = N3.frac (5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH2)) = q11EdgeS002G039082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P08AtanDown ^ 2) 1 4 q11EdgeS002G039082P08AtanH2 q11EdgeS002G039082P08AtanH1 q11EdgeS002G039082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_460e136b1272efe6 : q11EdgeS002G039082P08AtanH0 = N3.frac (1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanH0_exact : hsum (-q11EdgeS002G039082P08AtanDown ^ 2) 0 6 = q11EdgeS002G039082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge8 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (-301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P08AtanH0 = N3.frac (1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_460e136b1272efe6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P08AtanH1 = N3.frac (5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_14cf72ebf0008187
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-301794777965559177649 : Int) * (5364923621503250793289104872232677433826463803667953584028674743496268692526859559981247385069 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-1619105933153757218064132270593509366598893137917501839581578508268418016158778357271037627338739199601455281122781 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH1) = N3.frac (-1619105933153757218064132270593509366598893137917501839581578508268418016158778357271037627338739199601455281122781) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-1619105933153757218064132270593509366598893137917501839581578508268418016158778357271037627338739199601455281122781 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH1)) = N3.frac (1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P08AtanDown ^ 2)) * q11EdgeS002G039082P08AtanH1)) = q11EdgeS002G039082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P08AtanDown ^ 2) 0 5 q11EdgeS002G039082P08AtanH1 q11EdgeS002G039082P08AtanH0 q11EdgeS002G039082P08AtanH1_exact hBridge33
theorem q11EdgeS002G039082P08AtanP0_exact : (q11EdgeS002G039082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d11276714f78ea3 : q11EdgeS002G039082P08AtanP1 = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanP1_exact : (q11EdgeS002G039082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P08AtanP1 = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4d11276714f78ea3
  have hBridge2 : q11EdgeS002G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge10 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (301794777965559177649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P08AtanP0 * (q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301794777965559177649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (301794777965559177649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P08AtanP0 * (q11EdgeS002G039082P08AtanDown ^ 2)) = q11EdgeS002G039082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08AtanDown ^ 2) 0 q11EdgeS002G039082P08AtanP0 q11EdgeS002G039082P08AtanP1 q11EdgeS002G039082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5233fdb5f81bc145 : q11EdgeS002G039082P08AtanP2 = N3.frac (91080088007281163330071204088213141167201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanP2_exact : (q11EdgeS002G039082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P08AtanP2 = N3.frac (91080088007281163330071204088213141167201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5233fdb5f81bc145
  have hBridge2 : q11EdgeS002G039082P08AtanP1 = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4d11276714f78ea3
  have hBridge3 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge10 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301794777965559177649 : Int) * (301794777965559177649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (91080088007281163330071204088213141167201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P08AtanP1 * (q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (91080088007281163330071204088213141167201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91080088007281163330071204088213141167201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (91080088007281163330071204088213141167201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P08AtanP1 * (q11EdgeS002G039082P08AtanDown ^ 2)) = q11EdgeS002G039082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08AtanDown ^ 2) 1 q11EdgeS002G039082P08AtanP1 q11EdgeS002G039082P08AtanP2 q11EdgeS002G039082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab65aff731f29fc8 : q11EdgeS002G039082P08AtanP3 = N3.frac (27487494937241007940008363621235379439055272948414745571090449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanP3_exact : (q11EdgeS002G039082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P08AtanP3 = N3.frac (27487494937241007940008363621235379439055272948414745571090449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ab65aff731f29fc8
  have hBridge2 : q11EdgeS002G039082P08AtanP2 = N3.frac (91080088007281163330071204088213141167201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5233fdb5f81bc145
  have hBridge3 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge10 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91080088007281163330071204088213141167201 : Int) * (301794777965559177649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (27487494937241007940008363621235379439055272948414745571090449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P08AtanP2 * (q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (27487494937241007940008363621235379439055272948414745571090449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27487494937241007940008363621235379439055272948414745571090449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (27487494937241007940008363621235379439055272948414745571090449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P08AtanP2 * (q11EdgeS002G039082P08AtanDown ^ 2)) = q11EdgeS002G039082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08AtanDown ^ 2) 2 q11EdgeS002G039082P08AtanP2 q11EdgeS002G039082P08AtanP3 q11EdgeS002G039082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0f590f027aa783a7 : q11EdgeS002G039082P08AtanP4 = N3.frac (8295582431414081993743531968679998906622271874779652904667557034592531804638174401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanP4_exact : (q11EdgeS002G039082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P08AtanP4 = N3.frac (8295582431414081993743531968679998906622271874779652904667557034592531804638174401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0f590f027aa783a7
  have hBridge2 : q11EdgeS002G039082P08AtanP3 = N3.frac (27487494937241007940008363621235379439055272948414745571090449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ab65aff731f29fc8
  have hBridge3 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge10 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27487494937241007940008363621235379439055272948414745571090449 : Int) * (301794777965559177649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8295582431414081993743531968679998906622271874779652904667557034592531804638174401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P08AtanP3 * (q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (8295582431414081993743531968679998906622271874779652904667557034592531804638174401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8295582431414081993743531968679998906622271874779652904667557034592531804638174401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8295582431414081993743531968679998906622271874779652904667557034592531804638174401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P08AtanP3 * (q11EdgeS002G039082P08AtanDown ^ 2)) = q11EdgeS002G039082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08AtanDown ^ 2) 3 q11EdgeS002G039082P08AtanP3 q11EdgeS002G039082P08AtanP4 q11EdgeS002G039082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_55d3a390093f7527 : q11EdgeS002G039082P08AtanP5 = N3.frac (2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanP5_exact : (q11EdgeS002G039082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P08AtanP5 = N3.frac (2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_55d3a390093f7527
  have hBridge2 : q11EdgeS002G039082P08AtanP4 = N3.frac (8295582431414081993743531968679998906622271874779652904667557034592531804638174401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0f590f027aa783a7
  have hBridge3 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge10 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8295582431414081993743531968679998906622271874779652904667557034592531804638174401 : Int) * (301794777965559177649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P08AtanP4 * (q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P08AtanP4 * (q11EdgeS002G039082P08AtanDown ^ 2)) = q11EdgeS002G039082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08AtanDown ^ 2) 4 q11EdgeS002G039082P08AtanP4 q11EdgeS002G039082P08AtanP5 q11EdgeS002G039082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d53362bbb05c022 : q11EdgeS002G039082P08AtanP6 = N3.frac (755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanP6_exact : (q11EdgeS002G039082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P08AtanP6 = N3.frac (755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0d53362bbb05c022
  have hBridge2 : q11EdgeS002G039082P08AtanP5 = N3.frac (2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_55d3a390093f7527
  have hBridge3 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372241593 : Int) * (-17372241593 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (301794777965559177649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P08AtanDown ^ 2) = (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanDown) := pow_two q11EdgeS002G039082P08AtanDown
  have hBridge10 : (q11EdgeS002G039082P08AtanDown ^ 2) = N3.frac (301794777965559177649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2503563457983606420557217579757414345075714131994917244181890796098094985897155464120217175622203163249 : Int) * (301794777965559177649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P08AtanP5 * (q11EdgeS002G039082P08AtanDown ^ 2)) = N3.frac (755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P08AtanP5 * (q11EdgeS002G039082P08AtanDown ^ 2)) = q11EdgeS002G039082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P08AtanDown ^ 2) 5 q11EdgeS002G039082P08AtanP5 q11EdgeS002G039082P08AtanP6 q11EdgeS002G039082P08AtanP5_exact hBridge19
def q11EdgeS002G039082P08AtanSeries : QI := ⟨((-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271 : Rat) / (6435 * 2 ^ 494)), ((-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G039082P08AtanShifted : QI := ⟨((5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313 : Rat) / (613689422607421875 * 2 ^ 494)), ((5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS002G039082P08AtanPositive : QI := ⟨((43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849 : Rat) / (613689422607421875 * 2 ^ 494)), ((43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS002G039082P08AtanValue : QI := ⟨((1527148606889 : Rat) / 1099511627776), ((1527148606891 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_af65580b40e77f75 : q11EdgeS002G039082P08AtanSeries.lo = N3.frac (-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2692e41ac151e480 : q11EdgeS002G039082P08AtanSeries.hi = N3.frac (-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanSeries_exact : atser q11EdgeS002G039082P08AtanRatio = q11EdgeS002G039082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P08AtanRatio q11EdgeS002G039082P08AtanDown q11EdgeS002G039082P08AtanUp q11EdgeS002G039082P08AtanH0 q11EdgeS002G039082P08AtanP6 q11EdgeS002G039082P08AtanSeries
    q11EdgeS002G039082P08AtanDown_exact q11EdgeS002G039082P08AtanUp_exact q11EdgeS002G039082P08AtanH0_exact q11EdgeS002G039082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P08AtanDown = N3.frac (-17372241593) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G039082P08AtanUp = N3.frac (-69488966371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G039082P08AtanH0 = N3.frac (1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_460e136b1272efe6
  have hBridge7 : q11EdgeS002G039082P08AtanP6 = N3.frac (755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0d53362bbb05c022
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17372241593 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17372241592 rfl
  have hBridge11 : q11EdgeS002G039082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-17372241593 : Int) * (1217380460767800443411818670827599542728055540542107254450068748685583599289536174933357824633163338437853598168994339 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-21148627475055887578162639141125200508528107149419693413624518657625159483056325587855402804244240115172815923756112098957342027 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanH0) = N3.frac (-21148627475055887578162639141125200508528107149419693413624518657625159483056325587855402804244240115172815923756112098957342027) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G039082P08AtanDown) = N3.frac (17372241593) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17372241593) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17372241593 : Int) * (755562377924850043030571474379872031030861258523017064771748414386852853252048710746840126132696461270486446685310939021601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (13125812167892064945823533537781346779491714621925882800476542855743084729635965925298282132523795701727058272449335677008943617650393 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G039082P08AtanDown) * q11EdgeS002G039082P08AtanP6) = N3.frac (13125812167892064945823533537781346779491714621925882800476542855743084729635965925298282132523795701727058272449335677008943617650393) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13125812167892064945823533537781346779491714621925882800476542855743084729635965925298282132523795701727058272449335677008943617650393 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (13125812167892064945823533537781346779491714621925882800476542855743084729635965925298282132523795701727058272449335677008943617650393 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G039082P08AtanDown) * q11EdgeS002G039082P08AtanP6) / (13 : Rat)) = N3.frac (13125812167892064945823533537781346779491714621925882800476542855743084729635965925298282132523795701727058272449335677008943617650393) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-21148627475055887578162639141125200508528107149419693413624518657625159483056325587855402804244240115172815923756112098957342027 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (13125812167892064945823533537781346779491714621925882800476542855743084729635965925298282132523795701727058272449335677008943617650393 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanH0) - (((-q11EdgeS002G039082P08AtanDown) * q11EdgeS002G039082P08AtanP6) / (13 : Rat))) = N3.frac (-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-21148627475055887578162639141125200508528107149419693413624518657625159483056325587855402804244240115172815923756112098957342027 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (13125812167892064945823533537781346779491714621925882800476542855743084729635965925298282132523795701727058272449335677008943617650393 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-20773286465755197087768852002758195709464265427367755255837243401120890666701170035729645951661656240093734005301900383851196313741754467103493237828201 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanH0) + (((-q11EdgeS002G039082P08AtanDown) * q11EdgeS002G039082P08AtanP6) / (13 : Rat))) = N3.frac (-20773286465755197087768852002758195709464265427367755255837243401120890666701170035729645951661656240093734005301900383851196313741754467103493237828201) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-69488966371 : Int) * 274877906944 - (-17372241593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G039082P08AtanUp - q11EdgeS002G039082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-20773286465755197087768852002758195709464265427367755255837243401120890666701170035729645951661656240093734005301900383851196313741754467103493237828201 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanH0) + (((-q11EdgeS002G039082P08AtanDown) * q11EdgeS002G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P08AtanUp - q11EdgeS002G039082P08AtanDown)) = N3.frac (-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G039082P08AtanSeries.lo = N3.frac (-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af65580b40e77f75
  have hBridge53 : q11EdgeS002G039082P08AtanSeries.hi = N3.frac (-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2692e41ac151e480
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanH0) - (((-q11EdgeS002G039082P08AtanDown) * q11EdgeS002G039082P08AtanP6) / (13 : Rat))) = q11EdgeS002G039082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G039082P08AtanDown * q11EdgeS002G039082P08AtanH0) + (((-q11EdgeS002G039082P08AtanDown) * q11EdgeS002G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P08AtanUp - q11EdgeS002G039082P08AtanDown)) = q11EdgeS002G039082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4a9dacba508e0e12 : q11EdgeS002G039082P08AtanShifted.lo = N3.frac (5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bf091c7d29fcd87 : q11EdgeS002G039082P08AtanShifted.hi = N3.frac (5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanShifted_exact : atanS q11EdgeS002G039082P08AtanReduced = q11EdgeS002G039082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P08AtanReduced q11EdgeS002G039082P08AtanRatio q11EdgeS002G039082P08AtanIndex q11EdgeS002G039082P08AtanSeries q11EdgeS002G039082P08AtanShifted
    q11EdgeS002G039082P08AtanIndex_exact q11EdgeS002G039082P08AtanRatio_exact q11EdgeS002G039082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G039082P08AtanSeries.lo = N3.frac (-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af65580b40e77f75
  have hBridge9 : q11EdgeS002G039082P08AtanSeries.hi = N3.frac (-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2692e41ac151e480
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-20773286465755210082322898215902492074762467830901066952634719107744863138478597221383528291267922285393045203859645093638886038584074705957674711717271 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G039082P08AtanSeries.lo) = N3.frac (5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-20773286465455855827554949260954362192423669639939551597851778331174561743070615551313024150918997717767777618461355946952871651021607576768764577901161 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G039082P08AtanSeries.hi) = N3.frac (5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G039082P08AtanShifted.lo = N3.frac (5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a9dacba508e0e12
  have hBridge21 : q11EdgeS002G039082P08AtanShifted.hi = N3.frac (5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bf091c7d29fcd87
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G039082P08AtanSeries.lo) = q11EdgeS002G039082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G039082P08AtanSeries.hi) = q11EdgeS002G039082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G039082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d4286b54b3c280fd : q11EdgeS002G039082P08AtanPositive.lo = N3.frac (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d59cf2418dfe345 : q11EdgeS002G039082P08AtanPositive.hi = N3.frac (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P08AtanPositive_exact : atanP q11EdgeS002G039082P08AtanMagnitude = q11EdgeS002G039082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P08AtanMagnitude q11EdgeS002G039082P08AtanReduced q11EdgeS002G039082P08AtanShifted q11EdgeS002G039082P08AtanPositive
    q11EdgeS002G039082P08AtanReduced_exact q11EdgeS002G039082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P08AtanMagnitude = N3.frac (1430713929293753482031) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (1 : Int) * 263100601825000000000 < (1430713929293753482031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1167613327468753482030 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P08AtanShifted.lo = N3.frac (5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a9dacba508e0e12
  have hBridge24 : q11EdgeS002G039082P08AtanShifted.hi = N3.frac (5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bf091c7d29fcd87
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5708345797998729846589807098694045676479847636692341807898424383125545564388952053652011146467592990619808782786830415974353342425394694323911109177921838153729924071 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P08AtanShifted.hi) = N3.frac (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5708345797970181200099118074006779835805279168926730123881337768705916090186019953964092860528407171814464660803593012506404857365776348851725982253441958702043276313 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P08AtanShifted.lo) = N3.frac (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P08AtanPositive.lo = N3.frac (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4286b54b3c280fd
  have hBridge46 : q11EdgeS002G039082P08AtanPositive.hi = N3.frac (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d59cf2418dfe345
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P08AtanShifted.hi) = q11EdgeS002G039082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P08AtanShifted.lo) = q11EdgeS002G039082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P08AtanValue_exact : atanI q11EdgeS002G039082P08AtanArgument = q11EdgeS002G039082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P08AtanArgument q11EdgeS002G039082P08AtanMagnitude q11EdgeS002G039082P08AtanPositive q11EdgeS002G039082P08AtanValue
    q11EdgeS002G039082P08AtanMagnitude_exact q11EdgeS002G039082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P08AtanArgument = N3.frac (1430713929293753482031) (263100601825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263100601825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263100601824999999999 rfl
  have hInt7 : (0 : Int) * 263100601825000000000 ≤ (1430713929293753482031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430713929293753482031 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P08AtanPositive.lo = N3.frac (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4286b54b3c280fd
  have hBridge10 : q11EdgeS002G039082P08AtanPositive.hi = N3.frac (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d59cf2418dfe345
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1527148606889 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4134608670194686551636159873442865524083927520835868447986189979809186491809687644608024794537141405855462279473301914240678346296927554959762738531092214739657293824 rfl
  have hInt13 : (43596133090982307910579049223784773338140577412910487235217000570642999727257727868453160592948630244780162962052491074743920296103471936058081290469090395885842637849 : Int) * 1099511627776 < ((1527148606889 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27253597456810641587333493522993111315747680366740833670417989762674043413354674488945365476109063022915610067036466239403396221665916376205826765468907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P08AtanPositive.lo) = N3.frac (1527148606889) 1099511627776 := root129_rdn_cert (1527148606889 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1527148606891 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4135971489526926032741244967460436290491447623870070458313789716281065447208964751971196694130366444115299920625950026670862688256084331935962467825933702531280535551 rfl
  have hInt17 : (43596133091010856557226679279107065819509994147658278803433245224500512712052680866853495028413637874253274035388959500355724142895639122298486790233384494993357233127 : Int) * 1099511627776 ≤ (1527148606891 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27252234637478402106228408428975540549340160263706631660090390026202164457955397381582193576515837984655772425883818126973211879706759599229627036174066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS002G039082P08AtanPositive.hi) = N3.frac (1527148606891) 1099511627776 := root129_rup_cert (1527148606891 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P08AtanValue.lo = N3.frac (1527148606889) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G039082P08AtanValue.hi = N3.frac (1527148606891) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1527148606889 : Int) * 1099511627776 = (1527148606889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P08AtanPositive.lo) = q11EdgeS002G039082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1527148606891 : Int) * 1099511627776 = (1527148606891 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P08AtanPositive.hi) = q11EdgeS002G039082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P08 : EV := ⟨⟨((-750423391083 : Rat) / 1099511627776), ((-750423391057 : Rat) / 1099511627776)⟩, ⟨((315002449315 : Rat) / 2199023255552), ((19687653085 : Rat) / 137438953472)⟩, ⟨((1527148606889 : Rat) / 1099511627776), ((1527148606891 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G039082P08AtU_exact : edge q11EdgeS002G039082P08U q11EdgeS002G039082Y = q11EdgeS002G039082P08 := by
  refine q11Edge082_exact q11EdgeS002G039082P08U q11EdgeS002G039082Y q11EdgeS002G039082P08LogArgument q11EdgeS002G039082P08AtanArgument q11EdgeS002G039082P08LogValue q11EdgeS002G039082P08AtanValue q11EdgeS002G039082P08
    q11EdgeS002G039082P08LogArgument_exact q11EdgeS002G039082P08AtanArgument_exact q11EdgeS002G039082P08LogValue_exact q11EdgeS002G039082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P08U = N3.frac (1430713929293753482031) (1260559970508674845000) := rfl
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
  have hInt18 : (0 : Int) * 1260559970508674845000 ≤ (1430713929293753482031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430713929293753482031 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P08LogValue.lo = N3.frac (315002449315) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G039082P08LogValue.hi = N3.frac (19687653085) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315002449315 : Int) * (2199023255552 : Int) = (315002449315 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.lo) = N3.frac (315002449315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (19687653085 : Int) * (137438953472 : Int) = (19687653085 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.hi) = N3.frac (19687653085) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P08AtanValue.lo = N3.frac (1527148606889) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G039082P08AtanValue.hi = N3.frac (1527148606891) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315002449315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884020806237 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1884020806237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1430713929293753482031 : Int) * (-1884020806237 : Int) * (2772000690166519267109308989440000 : Int) = (-2695494810562523647223970712227347 : Int) * 1260559970508674845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2695494810562523647223970712227347) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (1527148606889 : Int) * (4331251078385186354858295296 : Int) = (1255605367339707003038828125 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P08AtanValue.lo) = N3.frac (1255605367339707003038828125) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2772000690166519267109308989440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2695494810562523647223970712227347 : Int) * 4331251078385186354858295296 + (1255605367339707003038828125 : Int) * 2772000690166519267109308989440000) * (2772000690166519267109308989440000 : Int) = (-1891907375465111165279120712227347 : Int) * 2772000690166519267109308989440000 * 4331251078385186354858295296 := rfl
  have hBridge57 : ((q11EdgeS002G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P08AtanValue.lo)) = N3.frac (-1891907375465111165279120712227347) (2772000690166519267109308989440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((19687653085 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117751300387 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.hi) - (1 : Rat)) = N3.frac (-117751300387) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1430713929293753482031 : Int) * (-117751300387 : Int) * (173250043135407454194331811840000 : Int) = (-168468425656133845025359487845997 : Int) * 1260559970508674845000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.hi) - (1 : Rat))) = N3.frac (-168468425656133845025359487845997) (173250043135407454194331811840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (1527148606891 : Int) * (4331251078385186354858295296 : Int) = (1255605367341351381800234375 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P08AtanValue.hi) = N3.frac (1255605367341351381800234375) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-168468425656133845025359487845997 : Int) * 4331251078385186354858295296 + (1255605367341351381800234375 : Int) * 173250043135407454194331811840000) * (173250043135407454194331811840000 : Int) = (-118244210962479789753350112845997 : Int) * 173250043135407454194331811840000 * 4331251078385186354858295296 := rfl
  have hBridge77 : ((q11EdgeS002G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P08AtanValue.hi)) = N3.frac (-118244210962479789753350112845997) (173250043135407454194331811840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2772000690166519267109308989440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-750423391083 : Int) * 2772000690166519267109308989440000 ≤ (-1891907375465111165279120712227347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111417941985331005333870611529728 rfl
  have hInt80 : (-1891907375465111165279120712227347 : Int) * 1099511627776 < ((-750423391083 : Int)+1) * 2772000690166519267109308989440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2660582748181188261775438377910271 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P08AtanValue.lo))) = N3.frac (-750423391083) 1099511627776 := root129_rdn_cert (-750423391083 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173250043135407454194331811840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-750423391057 : Int)-1) * 173250043135407454194331811840000 < (-118244210962479789753350112845997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172339151833055438882545051107327 rfl
  have hInt84 : (-118244210962479789753350112845997 : Int) * 1099511627776 ≤ (-750423391057 : Int) * 173250043135407454194331811840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910891302352015311786760732672 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P08AtanValue.hi))) = N3.frac (-750423391057) 1099511627776 := root129_rup_cert (-750423391057 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P08.g.lo = N3.frac (-750423391083) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-750423391083 : Int) * 1099511627776 = (-750423391083 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P08AtanValue.lo))) = q11EdgeS002G039082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P08.g.hi = N3.frac (-750423391057) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-750423391057 : Int) * 1099511627776 = (-750423391057 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P08AtanValue.hi))) = q11EdgeS002G039082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P08.l.lo = N3.frac (315002449315) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315002449315 : Int) * 2199023255552 = (315002449315 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.lo) = q11EdgeS002G039082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P08.l.hi = N3.frac (19687653085) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (19687653085 : Int) * 137438953472 = (19687653085 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P08LogValue.hi) = q11EdgeS002G039082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P08.a.lo = N3.frac (1527148606889) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1527148606889 : Int) * 1099511627776 = (1527148606889 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G039082P08AtanValue.lo = q11EdgeS002G039082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P08.a.hi = N3.frac (1527148606891) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1527148606891 : Int) * 1099511627776 = (1527148606891 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G039082P08AtanValue.hi = q11EdgeS002G039082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P08_exact : edge (q11EdgeS002G039082X - pinnedEdge 8) q11EdgeS002G039082Y = q11EdgeS002G039082P08 := by
  rw [q11EdgeS002G039082P08U_exact]
  exact q11EdgeS002G039082P08AtU_exact

end Li2Lean.P0.Q11Data
end
